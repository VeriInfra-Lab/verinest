//! Bound launch credentials and immutable template validation.
use super::{
    ArtifactStamp, BTreeMap, CandidateVerification, CreateOptions, File, GuestSecret,
    HotFanoutTemplate, LaunchCredentialStatus, LinuxWorker, NodeResult, PathBuf, TemplateArtifact,
    TemplateBinding, artifact_file_digest, check_trusted_path, core, fs, hash_token,
    launch_observation,
};
use sandbox_runtime::{RuntimeError, WorkcheckpointKernel};
use sandproof_controller_service::application::LifecycleLaunchTarget;
use sandproof_protocol::checkpoint::host::InitialWorkspaceTarget;
use std::borrow::Cow;

const MEMCG_WHOLE_ROOT_TEMPLATE: &str = "wholecheckpoint";
const MEMCG_WHOLE_ROOT_SCOPE: &str = "training-whole-root-v1";

fn initial_workspace<'a>(
    pin: Option<&HotFanoutTemplate>,
    target: Option<&'a InitialWorkspaceTarget>,
) -> NodeResult<Option<&'a InitialWorkspaceTarget>> {
    if pin.is_some_and(|pin| pin.checkpoint_bootstrap) {
        target
            .map(Some)
            .ok_or_else(|| "workspace requires its original accepted Create".into())
    } else {
        Ok(None)
    }
}

type LaunchTargets<'a> = (
    Option<&'a InitialWorkspaceTarget>,
    Option<&'a sandproof_controller_service::capture::RestoreLaunchTarget>,
    Option<&'a sandproof_controller_service::capture::ForkLaunchTarget>,
);

fn launch_targets<'a>(
    pin: Option<&HotFanoutTemplate>,
    target: &'a LifecycleLaunchTarget,
    generation: core::Generation,
) -> NodeResult<LaunchTargets<'a>> {
    match target {
        LifecycleLaunchTarget::Unmanaged => Ok((initial_workspace(pin, None)?, None, None)),
        LifecycleLaunchTarget::Create(workspace) => {
            Ok((initial_workspace(pin, Some(workspace))?, None, None))
        }
        LifecycleLaunchTarget::Resume(restore) => {
            if restore.generation() != generation {
                return Err("restore launch target belongs to another generation".into());
            }
            let restored = pin.is_some_and(|pin| pin.checkpoint_bootstrap);
            Ok((None, restored.then_some(restore), None))
        }
        LifecycleLaunchTarget::Fork(fork) => {
            if generation != 1 {
                return Err("fork launch target requires generation 1".into());
            }
            if fork.committed().branch_freeze().is_some() {
                return Err("fork launch target must be single-layer Mode 1".into());
            }
            if pin.is_some() {
                return Err("fork launch target forbids hot fan-out pins".into());
            }
            Ok((Some(&fork.workspace), None, Some(fork.as_ref())))
        }
    }
}

fn protected_boot_template<'a>(
    template: Option<&'a TemplateBinding>,
    workspace: Option<&InitialWorkspaceTarget>,
    primary: Option<&HotFanoutTemplate>,
    retained: &[HotFanoutTemplate],
) -> NodeResult<Option<Cow<'a, TemplateBinding>>> {
    let (Some(template), Some(workspace)) = (template, workspace) else {
        return Ok(template.map(Cow::Borrowed));
    };
    let pins = || {
        primary
            .into_iter()
            .chain(retained)
            .filter(|pin| pin.checkpoint_bootstrap)
    };
    if template.owner.is_none() || pins().next().is_none() {
        return Ok(Some(Cow::Borrowed(template)));
    }
    let owner = workspace.create.owner.as_str().parse::<u64>()?;
    if template.owner == Some(owner) {
        return Ok(Some(Cow::Borrowed(template)));
    }

    // The stored descriptor remains the native owner's admission authority.
    // Only the originally approved complete public descriptor selects a boot pin.
    let mut original = template.clone();
    original.owner = Some(owner);
    let original_digest = original
        .canonical_digest()
        .map_err(|_| "invalid original launch descriptor")?;
    if pins().any(|pin| pin.descriptor_digest == original_digest) {
        return Ok(Some(Cow::Owned(original)));
    }
    let admitted_digest = template
        .canonical_digest()
        .map_err(|_| "invalid admitted launch descriptor")?;
    if pins().any(|pin| pin.descriptor_digest == admitted_digest) {
        return Err("protected boot approval belongs to a different public owner".into());
    }
    Ok(Some(Cow::Borrowed(template)))
}

fn lifecycle_boot_pin<'a>(
    options: &CreateOptions,
    target: &LifecycleLaunchTarget,
    local_owner: core::TenantId,
    primary: Option<&'a HotFanoutTemplate>,
    retained: &'a [HotFanoutTemplate],
) -> NodeResult<Option<&'a HotFanoutTemplate>> {
    let workspace = match target {
        LifecycleLaunchTarget::Create(workspace) => Some(workspace),
        LifecycleLaunchTarget::Resume(restore) => Some(restore.original_workspace()),
        LifecycleLaunchTarget::Fork(fork) => Some(&fork.workspace),
        LifecycleLaunchTarget::Unmanaged => None,
    };
    let template =
        protected_boot_template(options.template.as_ref(), workspace, primary, retained)?;
    let pin = approved_deployment_template(primary, retained, template.as_deref())?;
    if pin.is_some_and(|pin| pin.checkpoint_bootstrap)
        && workspace.is_some()
        && options
            .template
            .as_ref()
            .and_then(|template| template.owner)
            .is_some_and(|owner| owner != local_owner.0)
    {
        return Err("launch template owner differs from the occupied slot".into());
    }
    Ok(pin)
}

impl GuestSecret {
    pub(super) fn boot_template(&self) -> NodeResult<Option<Cow<'_, TemplateBinding>>> {
        let workspace = self
            .workspace
            .as_ref()
            .or_else(|| {
                self.restore_target.as_ref().map(
                    sandproof_controller_service::capture::RestoreLaunchTarget::original_workspace,
                )
            })
            .or_else(|| self.fork_target.as_ref().map(|fork| &fork.workspace));
        protected_boot_template(
            self.template.as_ref(),
            workspace,
            self.hot_fanout.as_ref(),
            &[],
        )
    }
}

fn confirm_deployment_boot_pin<'a>(
    secret: &'a GuestSecret,
    primary: Option<&HotFanoutTemplate>,
    retained: &[HotFanoutTemplate],
) -> NodeResult<Option<&'a HotFanoutTemplate>> {
    let Some(accepted) = secret.hot_fanout.as_ref() else {
        return Ok(None);
    };
    let template = secret.boot_template()?;
    if approved_deployment_template(primary, retained, template.as_deref())? != Some(accepted) {
        return Err("original hot fan-out template approval changed".into());
    }
    Ok(Some(accepted))
}

fn launch_secret(
    pin: Option<&HotFanoutTemplate>,
    target: &sandproof_controller_service::application::LifecycleLaunchTarget,
    generation: core::Generation,
    token: &str,
    options: &CreateOptions,
) -> NodeResult<GuestSecret> {
    let (workspace, restore_target, fork_target) = launch_targets(pin, target, generation)?;
    Ok(GuestSecret {
        generation,
        token: token.to_owned(),
        sha512: hash_token(token),
        env_vars: options.env_vars.clone(),
        template: options.template.clone(),
        hot_fanout: pin.cloned(),
        workspace: workspace.cloned(),
        restore_target: restore_target.cloned(),
        fork_target: fork_target.cloned(),
    })
}

pub(super) fn secret_file_name(
    namespace: &str,
    sandbox: core::SandboxId,
    generation: core::Generation,
) -> String {
    format!("sb-{namespace}-{}-{generation}", sandbox.0)
}

fn is_memcg_kernel_template(template: &TemplateBinding) -> bool {
    let (memcg_sha, memcg_bytes) = WorkcheckpointKernel::MemcgStableV1.identity();
    template.kernel.sha256 == memcg_sha && template.kernel.size_bytes == memcg_bytes
}

fn approved_hot_template<'a>(
    configured: Option<&'a HotFanoutTemplate>,
    template: Option<&TemplateBinding>,
) -> NodeResult<Option<&'a HotFanoutTemplate>> {
    let (Some(pin), Some(template)) = (configured, template) else {
        workcheckpoint_boot(configured, template)?;
        return Ok(None);
    };
    let digest = template
        .canonical_digest()
        .map_err(|_| "invalid protected template descriptor")?;
    if digest != pin.descriptor_digest {
        if template.template_id == MEMCG_WHOLE_ROOT_TEMPLATE
            || (template.template_id == "workcheckpoint"
                && (pin.checkpoint_bootstrap || is_memcg_kernel_template(template)))
        {
            return Err("workcheckpoint differs from the approved descriptor".into());
        }
        return Ok(None);
    }
    if !pin.is_valid()
        || template.guest.is_some()
        || template
            .startup
            .as_ref()
            .is_some_and(|startup| !startup.argv.is_empty())
    {
        return Err("unsupported hot fan-out template descriptor".into());
    }
    workcheckpoint_boot(Some(pin), Some(template))?;
    Ok(Some(pin))
}

fn approved_deployment_template<'a>(
    primary: Option<&'a HotFanoutTemplate>,
    retained: &'a [HotFanoutTemplate],
    template: Option<&TemplateBinding>,
) -> NodeResult<Option<&'a HotFanoutTemplate>> {
    let mut approved = primary;
    if let Some(template) = template.filter(|_| !retained.is_empty()) {
        let digest = template
            .canonical_digest()
            .map_err(|_| "invalid protected template descriptor")?;
        if let Some(pin) = retained.iter().find(|pin| pin.descriptor_digest == digest) {
            approved = Some(pin);
        }
    }
    approved_hot_template(approved, template)
}

// Only the sealed Gate C parent implements the original-listener freeze and
// rebind protocol. The launch pin must still be the deployed approval for the
// same descriptor. This check alone supplies no freeze or capture authority.
pub(super) fn check_persistent_unload_parent(
    primary: Option<&HotFanoutTemplate>,
    retained: &[HotFanoutTemplate],
    accepted: Option<&HotFanoutTemplate>,
    template: Option<&TemplateBinding>,
) -> NodeResult<bool> {
    let Some(accepted) = accepted else {
        return Ok(false);
    };
    if template.is_none_or(|template| template.template_id != MEMCG_WHOLE_ROOT_TEMPLATE) {
        return Err("persistent unload is not enabled for hot fan-out parents".into());
    }
    if approved_deployment_template(primary, retained, template)? != Some(accepted) {
        return Err("original Gate C persistent-unload approval changed".into());
    }
    Ok(true)
}

pub(super) fn workcheckpoint_boot(
    pin: Option<&HotFanoutTemplate>,
    template: Option<&TemplateBinding>,
) -> NodeResult<(bool, Option<WorkcheckpointKernel>)> {
    let Some(template) = template.filter(|template| {
        matches!(
            template.template_id.as_str(),
            "workcheckpoint" | MEMCG_WHOLE_ROOT_TEMPLATE
        )
    }) else {
        return Ok((false, None));
    };
    let is_memcg_kernel = is_memcg_kernel_template(template);
    let Some(pin) = pin.filter(|pin| pin.checkpoint_bootstrap && pin.is_valid()) else {
        if template.template_id == MEMCG_WHOLE_ROOT_TEMPLATE || is_memcg_kernel {
            return Err("workcheckpoint MEMCG requires a protected template registration".into());
        }
        return Ok((false, None));
    };
    if template.canonical_digest().ok() != Some(pin.descriptor_digest) {
        return Err("workcheckpoint descriptor digest differs from protected registration".into());
    }
    if template.template_id == MEMCG_WHOLE_ROOT_TEMPLATE
        && pin
            .checkpoint_scope
            .as_ref()
            .map(sandproof_protocol::ResourceId::as_str)
            != Some(MEMCG_WHOLE_ROOT_SCOPE)
    {
        return Err("whole-root descriptor requires the training-whole-root-v1 scope".into());
    }
    let kernel = if is_memcg_kernel {
        Some(WorkcheckpointKernel::MemcgStableV1)
    } else if template.kernel.sha256 == sandbox_runtime::WORKCHECKPOINT_LEGACY_KERNEL_SHA256
        && template.kernel.size_bytes == sandbox_runtime::WORKCHECKPOINT_LEGACY_KERNEL_BYTES
    {
        None
    } else {
        return Err("workcheckpoint legacy MMIO requires the approved kernel identity".into());
    };
    Ok((true, kernel))
}

fn validate_secret_record(value: &GuestSecret, generation: core::Generation) -> bool {
    generation != 0
        && value.generation == generation
        && value.token.len() >= 32
        && !value
            .restore_target
            .as_ref()
            .is_some_and(|restore| restore.generation() != generation || value.workspace.is_some())
        && !value.fork_target.as_ref().is_some_and(|fork| {
            generation != 1
                || value.restore_target.is_some()
                || value.hot_fanout.is_some()
                || value.workspace.as_ref() != Some(&fork.workspace)
                || fork.committed().branch_freeze().is_some()
        })
        && value.sha512.len() == 128
        && hash_token(&value.token) == value.sha512
        && value
            .template
            .as_ref()
            .is_none_or(TemplateBinding::is_valid)
}

fn check_lifecycle_launch_targets_match(
    stored: &GuestSecret,
    pin: Option<&HotFanoutTemplate>,
    target: &LifecycleLaunchTarget,
    generation: core::Generation,
) -> NodeResult<()> {
    let (workspace, restore, fork) = launch_targets(pin, target, generation)?;
    if workspace != stored.workspace.as_ref()
        || restore != stored.restore_target.as_ref()
        || fork != stored.fork_target.as_ref()
    {
        return Err("stored credential differs from the original launch target".into());
    }
    Ok(())
}

impl LinuxWorker {
    pub(super) fn persistent_unload_parent(&self, secret: &GuestSecret) -> NodeResult<bool> {
        let template = secret.boot_template()?;
        check_persistent_unload_parent(
            self.config.hot_fanout_template.as_ref(),
            &self.config.retained_hot_fanout_templates,
            secret.hot_fanout.as_ref(),
            template.as_deref(),
        )
    }

    /// Revalidate the accepted generation against the current protected
    /// `workcheckpoint` approval before deriving snapshot compatibility.
    pub(super) fn require_checkpoint_snapshot_pin(&self, secret: &GuestSecret) -> NodeResult<bool> {
        let boot_template = secret.boot_template()?;
        let template = boot_template.as_deref();
        let accepted = workcheckpoint_boot(secret.hot_fanout.as_ref(), template)?;
        let protected = template.is_some_and(|binding| binding.template_id == "workcheckpoint")
            && self
                .config
                .hot_fanout_template
                .as_ref()
                .is_some_and(|pin| pin.checkpoint_bootstrap);
        if !accepted.0 && !protected {
            return Ok(false);
        }
        let pin = self
            .require_hot_fanout_pin(secret)?
            .ok_or("workcheckpoint snapshot lacks its original protected template")?;
        if !accepted.0 || workcheckpoint_boot(Some(pin), template)? != accepted {
            return Err("workcheckpoint snapshot boot approval changed".into());
        }
        Ok(true)
    }

    /// Create the root-only credential for one already bound native generation.
    /// The caller must use a CSPRNG and not log or pass the token in argv.
    /// # Errors
    /// Rejects reuse, malformed tokens, or a hash computation failure.
    pub fn put_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        token: &str,
    ) -> NodeResult<()> {
        self.put_launch_secret(sandbox, generation, token, &BTreeMap::new())
    }

    /// Store the exact creation environment in the same root-only record as
    /// the token. The original position is bound before this record; the VM
    /// cannot be booted until the same generation's credential is registered.
    /// # Errors
    /// Rejects reuse, invalid variables or an unsafe credential location.
    pub fn put_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        token: &str,
        env_vars: &BTreeMap<String, String>,
    ) -> NodeResult<()> {
        self.put_bound_launch_secret(
            sandbox,
            generation,
            token,
            &CreateOptions {
                env_vars: env_vars.clone(),
                ..CreateOptions::default()
            },
        )
    }

    /// Persist the exact admitted prebuilt template with the launch credential.
    /// # Errors
    /// Rejects invalid artifacts, credentials, configuration or record reuse.
    pub fn put_bound_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        token: &str,
        options: &CreateOptions,
    ) -> NodeResult<()> {
        self.put_lifecycle_launch_secret(
            sandbox,
            generation,
            token,
            options,
            &sandproof_controller_service::application::LifecycleLaunchTarget::Unmanaged,
        )
    }

    pub(crate) fn put_lifecycle_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        token: &str,
        options: &CreateOptions,
        target: &sandproof_controller_service::application::LifecycleLaunchTarget,
    ) -> NodeResult<()> {
        let context = self.credential_context_full(sandbox, generation)?;
        options.validate()?;
        if let Some(template) = &options.template {
            self.validate_template(template)?;
        }
        let env_vars = &options.env_vars;
        if token.len() < 32
            || token.len() > 128
            || !token
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'-' || c == b'_')
        {
            return Err("invalid guest access token shape".into());
        }
        if env_vars.iter().any(|(key, value)| {
            key.is_empty() || key.contains('=') || key.contains('\0') || value.contains('\0')
        }) {
            return Err("invalid guest initialization variable".into());
        }
        let hot_fanout = lifecycle_boot_pin(
            options,
            target,
            context.binding.owner,
            self.config.hot_fanout_template.as_ref(),
            &self.config.retained_hot_fanout_templates,
        )?;
        let value = launch_secret(hot_fanout, target, generation, token, options)?;
        if value.fork_target.is_some()
            && (value.restore_target.is_some() || value.hot_fanout.is_some())
        {
            return Err("fork launch target cannot be combined with restore or hot fan-out".into());
        }
        let path = self.secret_path(sandbox, generation);
        self.write_node_json(&path, &value)
    }

    /// Read a credential only for the authenticated API response or worker.
    /// # Errors
    /// Rejects a missing or malformed stored secret.
    pub fn token_for(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> NodeResult<String> {
        self.credential_context(sandbox, generation)?;
        Ok(self.secret(sandbox, generation)?.token)
    }

    /// A missing secret is distinguishable from a malformed or untrusted one.
    /// # Errors
    /// Refuses to treat a corrupt credential as safe to replace.
    pub fn has_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> NodeResult<bool> {
        self.credential_context(sandbox, generation)?;
        self.has_secret_record(sandbox, generation)
    }

    pub(super) fn has_secret_record(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> NodeResult<bool> {
        let path = self.secret_path(sandbox, generation);
        match fs::symlink_metadata(&path) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error.into()),
            Ok(_) => {
                Self::sync_node_record(&path)?;
                self.secret(sandbox, generation)?;
                Ok(true)
            }
        }
    }

    /// A present but mismatched initialization record cannot be reused after
    /// a controller restart; that would start the VM with the wrong inputs.
    /// # Errors
    /// Rejects unreadable, malformed or mismatched stored data.
    pub fn has_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        env_vars: &BTreeMap<String, String>,
    ) -> NodeResult<bool> {
        if !self.has_secret(sandbox, generation)? {
            return Ok(false);
        }
        if self.secret(sandbox, generation)?.env_vars != *env_vars {
            return Err("stored guest initialization differs from admitted create".into());
        }
        Ok(true)
    }

    /// # Errors
    /// A mismatched descriptor is not permission to replace or relaunch a VM.
    pub fn has_bound_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        options: &CreateOptions,
    ) -> NodeResult<bool> {
        Ok(self
            .bound_launch_secret(sandbox, generation, options)?
            .is_some())
    }

    pub(crate) fn has_lifecycle_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        options: &CreateOptions,
        target: &sandproof_controller_service::application::LifecycleLaunchTarget,
    ) -> NodeResult<bool> {
        let Some(stored) = self.bound_launch_secret(sandbox, generation, options)? else {
            return Ok(false);
        };
        check_lifecycle_launch_targets_match(
            &stored,
            self.require_hot_fanout_pin(&stored)?,
            target,
            generation,
        )?;
        Ok(true)
    }

    fn bound_launch_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        options: &CreateOptions,
    ) -> NodeResult<Option<GuestSecret>> {
        self.credential_context(sandbox, generation)?;
        let path = self.secret_path(sandbox, generation);
        let stored = match fs::symlink_metadata(&path) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error.into()),
            Ok(_) => {
                Self::sync_node_record(&path)?;
                self.secret(sandbox, generation)?
            }
        };
        if stored.env_vars != options.env_vars || stored.template != options.template {
            return Err("stored template or initialization differs from admitted create".into());
        }
        self.require_hot_fanout_pin(&stored)?;
        Ok(Some(stored))
    }

    /// Classify only a target credential fault after its original index binding
    /// and physical resources have been checked by the caller. This is not
    /// authentication, permission to replace a secret, or cleanup evidence.
    /// # Errors
    /// Untrusted paths and changed launch configuration remain global errors.
    pub fn audit_launch_credential(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        options: &CreateOptions,
        original_digest: &[u8; 32],
    ) -> NodeResult<LaunchCredentialStatus> {
        launch_observation::credential_status(
            &self.secret_path(sandbox, generation),
            generation,
            options,
            original_digest,
            |stored| self.require_hot_fanout_pin(stored).map(|_| ()),
        )
    }

    /// Read the approved checkpoint bound to an existing local generation.
    /// Header fields and caller-supplied template aliases cannot select it.
    /// # Errors
    /// Rejects an unknown generation or replaced protected approval.
    pub fn hot_fanout_template_for_generation(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> NodeResult<Option<HotFanoutTemplate>> {
        self.credential_context(sandbox, generation)?;
        let secret = self.secret(sandbox, generation)?;
        Ok(self.require_hot_fanout_pin(&secret)?.cloned())
    }

    pub(super) fn require_hot_fanout_pin<'a>(
        &self,
        secret: &'a GuestSecret,
    ) -> NodeResult<Option<&'a HotFanoutTemplate>> {
        confirm_deployment_boot_pin(
            secret,
            self.config.hot_fanout_template.as_ref(),
            &self.config.retained_hot_fanout_templates,
        )
    }

    /// Check protected inputs and cgroup limits before controller admission.
    /// # Errors
    /// Rejects missing, modified or untrusted artifacts and unavailable host limits.
    pub fn validate_template(&self, template: &TemplateBinding) -> NodeResult<()> {
        if !template.is_valid() {
            return Err("invalid template descriptor".into());
        }
        self.validate_artifact(&template.kernel)?;
        self.validate_artifact(&template.rootfs)?;
        let mut resources = self
            .config
            .host_resources
            .clone()
            .ok_or("templates require explicit host resources")?;
        resources.memory_max_bytes = template.resources.host_memory_bytes;
        resources.validate(template.resources.memory_mib)?;
        Ok(())
    }

    /// Reuse completed registry hashes only for unchanged, trusted sealed files.
    /// Missing/stale evidence leaves the normal node cache/hash checks in place.
    pub fn cache_candidate_verification(
        &self,
        template: &TemplateBinding,
        verification: &CandidateVerification,
    ) {
        for artifact in [&template.kernel, &template.rootfs] {
            let Ok(stamp) = ArtifactStamp::read(artifact) else {
                continue;
            };
            if verification.matches(artifact)
                && ArtifactStamp::read(artifact).is_ok_and(|current| current == stamp)
            {
                let Ok(mut cache) = self.validated_artifacts.lock() else {
                    return;
                };
                cache.insert(artifact.path.clone(), stamp);
            }
        }
    }

    pub(super) fn validate_artifact(&self, artifact: &TemplateArtifact) -> NodeResult<()> {
        self.validate_artifact_with(artifact, artifact_file_digest)
    }

    pub(super) fn verify_cold_rootfs(
        &self,
        artifact: &TemplateArtifact,
        disk: &File,
    ) -> Result<(), RuntimeError> {
        let stamp = ArtifactStamp::from_metadata(artifact, &disk.metadata()?)
            .map_err(|_| RuntimeError::IdentityMismatch("cold template type or size"))?;
        let verified = self.validated_artifacts.lock().map_err(|_| {
            RuntimeError::IdentityMismatch("cold template verification unavailable")
        })?;
        if verified.get(&artifact.path) != Some(&stamp) {
            return Err(RuntimeError::IdentityMismatch(
                "cold template verification changed",
            ));
        }
        Ok(())
    }

    pub(super) fn validate_artifact_with(
        &self,
        artifact: &TemplateArtifact,
        hash: impl FnOnce(File) -> std::io::Result<String>,
    ) -> NodeResult<()> {
        let stamp = ArtifactStamp::read(artifact)?;
        let cached = self
            .validated_artifacts
            .lock()
            .map_err(|_| "artifact cache lock failed")?
            .get(&artifact.path)
            == Some(&stamp);
        // Neither a full hash nor filesystem I/O runs under the shared cache
        // lock. A concurrent miss may hash twice, within the caller's bounded
        // work allowance; it cannot make another sandbox wait for this hash.
        if !cached && hash(File::open(&artifact.path)?)? != artifact.sha256 {
            return Err("template artifact digest mismatch or changed during verification".into());
        }
        if ArtifactStamp::read(artifact)? != stamp {
            return Err("template artifact digest mismatch or changed during verification".into());
        }
        if !cached {
            self.validated_artifacts
                .lock()
                .map_err(|_| "artifact cache lock failed")?
                .insert(artifact.path.clone(), stamp);
        }
        Ok(())
    }

    pub(super) fn secret_for_vm(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
    ) -> NodeResult<GuestSecret> {
        let context = self.original_source_context(&sandproof_protocol::ResourceRef {
            kind: sandproof_protocol::ResourceKind::Vm,
            id: sandproof_protocol::ResourceId::try_from(self.vm_name(vm))?,
        })?;
        if context.binding.sandbox != sandbox || context.binding.vm != vm {
            return Err("credential VM differs from original sandbox binding".into());
        }
        self.secret(sandbox, context.binding.generation)
    }

    pub(super) fn secret_path(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> PathBuf {
        self.config.state_dir.join("secrets").join(secret_file_name(
            &self.config.namespace,
            sandbox,
            generation,
        ))
    }

    pub(super) fn secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> NodeResult<GuestSecret> {
        let path = self.secret_path(sandbox, generation);
        check_trusted_path(&path)?;
        let value: GuestSecret = crate::json_file::from_reader(File::open(&path)?)?;
        if !validate_secret_record(&value, generation) {
            return Err("stored guest secret hash mismatch".into());
        }
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn explicit_generation_names_are_distinct_and_fit_the_original_entry_bound() {
        assert_eq!(secret_file_name("ns", core::SandboxId(1), 1), "sb-ns-1-1");
        assert_ne!(
            secret_file_name("ns", core::SandboxId(1), 1),
            secret_file_name("ns", core::SandboxId(1), 2)
        );
        let maximum = secret_file_name("0123456789abcdef", core::SandboxId(u64::MAX), u64::MAX);
        assert!(maximum.len() <= 64);
        assert!(sandproof_protocol::ResourceId::try_from(maximum).is_ok());
    }
}

#[cfg(test)]
mod hot_fanout_tests {
    use super::*;
    use sandproof_controller_service::templates::ResourceShape;

    // Test-only fixture constants (never compiled into production code).
    const MEMCG_STABLE_REVISION: &str = "memcg-stable-v1";
    const MEMCG_STABLE_ROOTFS_SHA256: &str =
        "4744e72567e92336955ca20017bd8977f0e8037dac26fb9ffc264d0eb5df1c5d";
    const MEMCG_STABLE_ROOTFS_BYTES: u64 = 10_737_418_240;
    const MEMCG_WHOLE_ROOT_GATE_C_REVISION: &str = "stable-memcg-gate-c-v2";
    const MEMCG_WHOLE_ROOT_GATE_C_ROOTFS_SHA256: &str =
        "7d85af4251c3a3c6420e58aed76751903e441c81f800f7fa491b06ba507aff48";
    const MEMCG_WHOLE_ROOT_GATE_C_V3_REVISION: &str = "stable-memcg-gate-c-v3";
    const MEMCG_WHOLE_ROOT_GATE_C_V3_ROOTFS_SHA256: &str =
        "28bad31a2d2ca7697941c6fc1b76442c264b07a801d26bd0574c8f7014e1c721";
    const MEMCG_WHOLE_ROOT_GATE_C_SELECTED_SAVE_REVISION: &str =
        "stable-memcg-gate-c-selected-save-v1";
    const MEMCG_WHOLE_ROOT_GATE_C_SELECTED_SAVE_ROOTFS_SHA256: &str =
        "55c6972fdc7e529e74cc43b8e2dc8da0df46208c51475845810c92e6419aee7a";
    const MEMCG_WHOLE_ROOT_B_ONLY_V7_REVISION: &str = "stable-memcg-b-only-v7";
    const MEMCG_WHOLE_ROOT_B_ONLY_V7_ROOTFS_SHA256: &str =
        "c9605880ff1734725da2342b8ed6daea7c0dfbc10ffcfb0ca030b753965dfb11";
    const MEMCG_SESSION_RESTORE_REVISION: &str = "stable-memcg-session-restore-v1";
    const MEMCG_SESSION_RESTORE_ROOTFS_SHA256: &str =
        "5881b496d332c4889b7698f0f7838e1bb55d7513ea9e7fc7092f364ac8d4bf42";
    const MEMCG_SESSION_RETIRE_SDK_REVISION: &str = "stable-memcg-session-retire-sdk-v1";
    const MEMCG_SESSION_RETIRE_SDK_ROOTFS_SHA256: &str =
        "18424a2259afbb00eaeda487abbd30123fe0b4e5bcabbb4393697c29b421efcf";
    const MEMCG_SESSION_ACTIVE_SDK_REVISION: &str = "stable-memcg-session-active-sdk-v1";
    const MEMCG_SESSION_ACTIVE_SDK_ROOTFS_SHA256: &str =
        "808484c00b6487de6ead709ae604836a4ca2f280ff3a30efb62c78dc3f2135cc";
    const MEMCG_SESSION_FENCED_RESUME_REVISION: &str = "stable-memcg-session-fenced-resume-v1";
    const MEMCG_SESSION_FENCED_RESUME_ROOTFS_SHA256: &str =
        "bff3ff33359fb35be848aa3dc74ea6271efa26c4a3bd74cdf5293c535346a7a0";
    const MEMCG_SESSION_FENCED_RESUME_V2_REVISION: &str = "stable-memcg-session-fenced-resume-v2";
    const MEMCG_SESSION_FENCED_RESUME_V2_ROOTFS_SHA256: &str =
        "4c28940307e50ce0d3e67ab4c8d9def4ed39ac8a7ef0c54e558c02ceedf1a944";
    const MEMCG_SESSION_FENCED_RESUME_V3_REVISION: &str = "stable-memcg-session-fenced-resume-v3";
    const MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256: &str =
        "7c9b0be7e6a61ccd6ee9a1adb161e1425f72bb6688a218b12a759a889f4f691e";
    const MEMCG_SELECTED_LISTENER_REVISION: &str = "stable-memcg-selected-listener-v1";
    const MEMCG_SELECTED_LISTENER_ROOTFS_SHA256: &str =
        "b5efa3444531124cc0603cce31bed267988c81a925daf6d82c1409ef2a73719e";
    const MEMCG_SELECTED_LISTENER_V2_REVISION: &str = "stable-memcg-selected-listener-v2";
    const MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256: &str =
        "29102c1d58812291f1a2fdbbc493587c6ff2c5493f405031cb227828c0c93790";
    const MEMCG_SESSION_FREEZE_EVIDENCE_REVISION: &str = "stable-memcg-session-freeze-evidence-v1";
    const MEMCG_SESSION_FREEZE_EVIDENCE_ROOTFS_SHA256: &str =
        "c153796737353658abaaa7fd454f9b51921161615c69c560837ff279bda83c4d";

    fn descriptor() -> TemplateBinding {
        TemplateBinding {
            template_id: "agent".into(),
            revision: "v1".into(),
            owner: Some(1),
            kernel: TemplateArtifact {
                path: "/protected/vmlinux".into(),
                sha256: "a".repeat(64),
                size_bytes: 4096,
            },
            rootfs: TemplateArtifact {
                path: "/protected/rootfs".into(),
                sha256: "b".repeat(64),
                size_bytes: 1024 * 1024,
            },
            resources: ResourceShape {
                cpu_count: 2,
                memory_mib: 128,
                disk_bytes: 1024 * 1024,
                host_memory_bytes: 256 * 1024 * 1024,
            },
            envd_version: "0.9.0".into(),
            guest: None,
            startup: None,
        }
    }

    fn reallocated_boot() -> (TemplateBinding, HotFanoutTemplate, CreateOptions) {
        let mut registered = descriptor();
        registered.template_id = "workcheckpoint".into();
        registered.revision = MEMCG_STABLE_REVISION.into();
        let (kernel_digest, kernel_bytes) = WorkcheckpointKernel::MemcgStableV1.identity();
        registered.kernel.sha256 = kernel_digest.into();
        registered.kernel.size_bytes = kernel_bytes;
        registered.rootfs.sha256 = MEMCG_STABLE_ROOTFS_SHA256.into();
        registered.rootfs.size_bytes = MEMCG_STABLE_ROOTFS_BYTES;
        registered.resources.disk_bytes = MEMCG_STABLE_ROOTFS_BYTES;
        let pin = HotFanoutTemplate {
            descriptor_digest: registered.canonical_digest().unwrap(),
            checkpoint_id: "workspace-start".into(),
            max_branches: 2,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-workspace".try_into().unwrap()),
        };
        let options = CreateOptions {
            template: Some(TemplateBinding {
                owner: Some(2),
                ..registered.clone()
            }),
            ..CreateOptions::default()
        };
        (registered, pin, options)
    }

    fn create_target(owner: &str) -> InitialWorkspaceTarget {
        InitialWorkspaceTarget {
            create: sandproof_protocol::lifecycle::OperationKey {
                deployment: "deployment".try_into().unwrap(),
                owner: owner.try_into().unwrap(),
                window: 2.try_into().unwrap(),
                sequence: 5.try_into().unwrap(),
            },
            session: "sandbox-2".try_into().unwrap(),
            startup_deadline_ms: std::num::NonZeroU64::new(90_000),
        }
    }

    #[test]
    fn lifecycle_boot_keeps_original_pin_after_local_owner_reallocation() {
        let (registered, pin, mut options) = reallocated_boot();
        let target = |owner: &str| LifecycleLaunchTarget::Create(create_target(owner));
        assert!(approved_deployment_template(Some(&pin), &[], options.template.as_ref()).is_err());

        let accepted = target("1");
        let boot =
            lifecycle_boot_pin(&options, &accepted, core::TenantId(2), Some(&pin), &[]).unwrap();
        let credential = launch_secret(boot, &accepted, 1, &"a".repeat(32), &options).unwrap();
        assert_eq!(credential.template, options.template);
        assert_eq!(credential.template.as_ref().unwrap().owner, Some(2));
        assert_eq!(
            credential.boot_template().unwrap().as_deref(),
            Some(&registered)
        );
        assert_eq!(
            confirm_deployment_boot_pin(&credential, None, std::slice::from_ref(&pin)).unwrap(),
            Some(&pin)
        );
        assert!(confirm_deployment_boot_pin(&credential, None, &[]).is_err());
        assert_eq!(
            workcheckpoint_boot(Some(&pin), credential.boot_template().unwrap().as_deref())
                .unwrap(),
            (true, Some(WorkcheckpointKernel::MemcgStableV1)),
        );

        assert!(
            lifecycle_boot_pin(&options, &target("3"), core::TenantId(2), Some(&pin), &[]).is_err()
        );
        assert!(
            lifecycle_boot_pin(&options, &accepted, core::TenantId(3), Some(&pin), &[]).is_err()
        );

        options.template.as_mut().unwrap().rootfs.path = "/protected/substituted-rootfs".into();
        assert!(
            lifecycle_boot_pin(&options, &accepted, core::TenantId(2), Some(&pin), &[]).is_err()
        );
    }

    #[test]
    fn resume_boot_retains_original_owner_and_snapshot_identity() {
        let (registered, pin, options) = reallocated_boot();
        let original = create_target("1");
        let restore = serde_json::from_value(serde_json::json!({
            "original_workspace": original,
            "generation": 2,
            "work_binding": sandproof_protocol::lifecycle::ContentDigest::from_sha256([7; 32]),
        }))
        .unwrap();
        let target = LifecycleLaunchTarget::Resume(restore);
        let boot =
            lifecycle_boot_pin(&options, &target, core::TenantId(2), Some(&pin), &[]).unwrap();
        let credential = launch_secret(boot, &target, 2, &"b".repeat(32), &options).unwrap();
        assert!(credential.workspace.is_none());
        assert_eq!(credential.template, options.template);
        assert_eq!(
            confirm_deployment_boot_pin(&credential, Some(&pin), &[]).unwrap(),
            Some(&pin)
        );
        let reopened: GuestSecret =
            serde_json::from_slice(&serde_json::to_vec(&credential).unwrap()).unwrap();
        let source_template = reopened.boot_template().unwrap().unwrap();
        assert_eq!(source_template.as_ref(), &registered);
        let cpu = sandproof_protocol::lifecycle::ContentDigest::from_sha256([3; 32]);
        let compatibility = super::super::full_capture::expected_compatibility;
        assert_eq!(
            compatibility(&source_template, [4; 32], [5; 32], cpu).unwrap(),
            compatibility(&registered, [4; 32], [5; 32], cpu).unwrap(),
        );
        assert_ne!(
            compatibility(&source_template, [4; 32], [5; 32], cpu).unwrap(),
            compatibility(options.template.as_ref().unwrap(), [4; 32], [5; 32], cpu).unwrap(),
        );
    }

    #[test]
    #[ignore = "requires root and SANDPROOF_ARTIFACT_TEST_PARENT in a trusted private directory; no KVM or VM"]
    fn reallocated_owner_launch_credential_reopens_under_original_pin() {
        use sha2::{Digest, Sha256};
        use std::os::unix::fs::PermissionsExt;

        assert_eq!(rustix::process::geteuid().as_raw(), 0);
        let parent = std::env::var_os("SANDPROOF_ARTIFACT_TEST_PARENT").unwrap();
        let directory = tempfile::tempdir_in(parent).unwrap();
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let path = directory.path().join("credential");
        let (_, pin, options) = reallocated_boot();
        let target = LifecycleLaunchTarget::Create(create_target("1"));
        let boot =
            lifecycle_boot_pin(&options, &target, core::TenantId(2), Some(&pin), &[]).unwrap();
        let mut credential = launch_secret(boot, &target, 1, &"a".repeat(32), &options).unwrap();
        let digest = Sha256::digest(credential.token.as_bytes()).into();
        fs::write(&path, serde_json::to_vec(&credential).unwrap()).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();

        let inspect = |options: &CreateOptions, retained: &[HotFanoutTemplate]| {
            launch_observation::credential_status(&path, 1, options, &digest, |stored| {
                confirm_deployment_boot_pin(stored, None, retained).map(|_| ())
            })
        };
        let retained = std::slice::from_ref(&pin);
        assert_eq!(
            inspect(&options, retained).unwrap(),
            LaunchCredentialStatus::Intact
        );
        assert!(inspect(&options, &[]).is_err());
        let mut foreign_local = options.clone();
        foreign_local.template.as_mut().unwrap().owner = Some(3);
        assert!(inspect(&foreign_local, retained).is_err());

        credential.workspace.as_mut().unwrap().create.owner = "3".try_into().unwrap();
        fs::write(&path, serde_json::to_vec(&credential).unwrap()).unwrap();
        assert!(inspect(&options, retained).is_err());
    }

    fn restore_boot_descriptor() -> TemplateBinding {
        let mut template = descriptor();
        template.template_id = MEMCG_WHOLE_ROOT_TEMPLATE.into();
        let (kernel, kernel_bytes) = WorkcheckpointKernel::MemcgStableV1.identity();
        template.kernel.sha256 = kernel.into();
        template.kernel.size_bytes = kernel_bytes;
        template.rootfs.size_bytes = MEMCG_STABLE_ROOTFS_BYTES;
        template.resources.disk_bytes = MEMCG_STABLE_ROOTFS_BYTES;
        template.resources.memory_mib = 2048;
        template.resources.host_memory_bytes = 3072 * 1024 * 1024;
        template.startup = Some(sandproof_controller_service::templates::TemplateStartup {
            env_vars: BTreeMap::default(),
            user: "ubuntu".into(),
            workdir: "/home/ubuntu".into(),
            argv: Vec::new(),
        });
        template
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "single end-to-end test scenario")]
    fn ordinary_restore_guest_revisions_keep_distinct_exact_boot_pins() {
        let mut template = restore_boot_descriptor();
        let pin_for = |template: &TemplateBinding| HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: "trained".into(),
            max_branches: 2,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-whole-root-v1".try_into().unwrap()),
        };
        for (revision, expected, foreign) in [
            (
                MEMCG_SESSION_RESTORE_REVISION,
                MEMCG_SESSION_RESTORE_ROOTFS_SHA256,
                MEMCG_SESSION_RETIRE_SDK_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_RETIRE_SDK_REVISION,
                MEMCG_SESSION_RETIRE_SDK_ROOTFS_SHA256,
                MEMCG_SESSION_RESTORE_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_RETIRE_SDK_REVISION,
                MEMCG_SESSION_RETIRE_SDK_ROOTFS_SHA256,
                MEMCG_SESSION_ACTIVE_SDK_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_ACTIVE_SDK_REVISION,
                MEMCG_SESSION_ACTIVE_SDK_ROOTFS_SHA256,
                MEMCG_SESSION_RETIRE_SDK_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_ACTIVE_SDK_REVISION,
                MEMCG_SESSION_ACTIVE_SDK_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_REVISION,
                MEMCG_SESSION_FENCED_RESUME_ROOTFS_SHA256,
                MEMCG_SESSION_ACTIVE_SDK_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_REVISION,
                MEMCG_SESSION_FENCED_RESUME_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_V2_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_V2_REVISION,
                MEMCG_SESSION_FENCED_RESUME_V2_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_V2_REVISION,
                MEMCG_SESSION_FENCED_RESUME_V2_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_V3_REVISION,
                MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_V2_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_RETIRE_SDK_REVISION,
                MEMCG_SESSION_RETIRE_SDK_ROOTFS_SHA256,
                MEMCG_SELECTED_LISTENER_ROOTFS_SHA256,
            ),
            (
                MEMCG_SELECTED_LISTENER_REVISION,
                MEMCG_SELECTED_LISTENER_ROOTFS_SHA256,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
            ),
            (
                MEMCG_SELECTED_LISTENER_V2_REVISION,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
                MEMCG_SELECTED_LISTENER_ROOTFS_SHA256,
            ),
            (
                MEMCG_SELECTED_LISTENER_V2_REVISION,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
                "68bb72b8e20031bc51d9030939f6583039b9f95655bcc0e520c6a9c08c0361ad",
            ),
            (
                MEMCG_SELECTED_LISTENER_V2_REVISION,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_V3_REVISION,
                MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FENCED_RESUME_V3_REVISION,
                MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256,
                MEMCG_SESSION_FREEZE_EVIDENCE_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FREEZE_EVIDENCE_REVISION,
                MEMCG_SESSION_FREEZE_EVIDENCE_ROOTFS_SHA256,
                MEMCG_SESSION_FENCED_RESUME_V3_ROOTFS_SHA256,
            ),
            (
                MEMCG_SESSION_FREEZE_EVIDENCE_REVISION,
                MEMCG_SESSION_FREEZE_EVIDENCE_ROOTFS_SHA256,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
            ),
            (
                MEMCG_SELECTED_LISTENER_V2_REVISION,
                MEMCG_SELECTED_LISTENER_V2_ROOTFS_SHA256,
                MEMCG_SESSION_FREEZE_EVIDENCE_ROOTFS_SHA256,
            ),
        ] {
            template.revision = revision.into();
            template.rootfs.sha256 = expected.into();
            let pin = pin_for(&template);
            assert_eq!(
                workcheckpoint_boot(Some(&pin), Some(&template)).unwrap(),
                (true, Some(WorkcheckpointKernel::MemcgStableV1))
            );
            assert!(workcheckpoint_boot(None, Some(&template)).is_err());
            let mut wrong = template.clone();
            wrong.rootfs.sha256 = foreign.into();
            // Mismatched descriptor digest is rejected; matching pin binds the new rootfs/startup.
            assert!(workcheckpoint_boot(Some(&pin), Some(&wrong)).is_err());
            assert_eq!(
                workcheckpoint_boot(Some(&pin_for(&wrong)), Some(&wrong)).unwrap(),
                (true, Some(WorkcheckpointKernel::MemcgStableV1))
            );
            wrong = template.clone();
            wrong.startup.as_mut().unwrap().user = "root".into();
            assert!(workcheckpoint_boot(Some(&pin), Some(&wrong)).is_err());
            assert_eq!(
                workcheckpoint_boot(Some(&pin_for(&wrong)), Some(&wrong)).unwrap(),
                (true, Some(WorkcheckpointKernel::MemcgStableV1))
            );
            wrong = template.clone();
            wrong.startup.as_mut().unwrap().workdir = "/root".into();
            assert!(workcheckpoint_boot(Some(&pin), Some(&wrong)).is_err());
            assert_eq!(
                workcheckpoint_boot(Some(&pin_for(&wrong)), Some(&wrong)).unwrap(),
                (true, Some(WorkcheckpointKernel::MemcgStableV1))
            );
            wrong = template.clone();
            wrong.owner = Some(190);
            assert!(workcheckpoint_boot(Some(&pin), Some(&wrong)).is_err());
        }
    }

    #[test]
    fn pin_checks_exact_local_owner_artifacts_and_revision() {
        let mut template = descriptor();
        let pin = HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: "trained".into(),
            max_branches: 4,
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
        };
        assert!(
            approved_hot_template(None, Some(&template))
                .unwrap()
                .is_none()
        );
        assert!(approved_hot_template(Some(&pin), None).unwrap().is_none());
        assert_eq!(
            approved_hot_template(Some(&pin), Some(&template)).unwrap(),
            Some(&pin)
        );
        template.owner = Some(2);
        assert!(
            approved_hot_template(Some(&pin), Some(&template))
                .unwrap()
                .is_none()
        );
        template.owner = Some(1);
        template.rootfs.sha256 = "c".repeat(64);
        assert!(
            approved_hot_template(Some(&pin), Some(&template))
                .unwrap()
                .is_none()
        );
        let mut template = descriptor();
        template.revision = "v2".into();
        assert!(
            approved_hot_template(Some(&pin), Some(&template))
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn legacy_mmio_requires_the_exact_registered_workcheckpoint_kernel() {
        let mut template = descriptor();
        template.template_id = "workcheckpoint".into();
        template.kernel.sha256 = sandbox_runtime::WORKCHECKPOINT_LEGACY_KERNEL_SHA256.into();
        template.kernel.size_bytes = sandbox_runtime::WORKCHECKPOINT_LEGACY_KERNEL_BYTES;
        let mut pin = HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: "trained".into(),
            max_branches: 4,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("workspace".try_into().unwrap()),
        };
        let selected = approved_hot_template(Some(&pin), Some(&template)).unwrap();
        assert_eq!(
            workcheckpoint_boot(selected, Some(&template)).unwrap(),
            (true, None)
        );
        assert_eq!(
            workcheckpoint_boot(None, Some(&template)).unwrap(),
            (false, None)
        );
        let old_pin = HotFanoutTemplate {
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
            ..pin.clone()
        };
        assert_eq!(
            workcheckpoint_boot(Some(&old_pin), Some(&template)).unwrap(),
            (false, None)
        );

        template.kernel.sha256 = "a".repeat(64);
        assert!(approved_hot_template(Some(&pin), Some(&template)).is_err());
        pin.descriptor_digest = template.canonical_digest().unwrap();
        assert!(approved_hot_template(Some(&pin), Some(&template)).is_err());
        template.kernel.sha256 = sandbox_runtime::WORKCHECKPOINT_LEGACY_KERNEL_SHA256.into();
        template.kernel.size_bytes += 1;
        pin.descriptor_digest = template.canonical_digest().unwrap();
        assert!(approved_hot_template(Some(&pin), Some(&template)).is_err());
        template.template_id = "another-product".into();
        pin.descriptor_digest = template.canonical_digest().unwrap();
        let selected = approved_hot_template(Some(&pin), Some(&template)).unwrap();
        assert_eq!(
            workcheckpoint_boot(selected, Some(&template)).unwrap(),
            (false, None)
        );
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "single end-to-end test scenario")]
    fn persistent_unload_requires_the_original_gate_c_approval_for_hot_parents() {
        let mut gate_c = descriptor();
        gate_c.template_id = MEMCG_WHOLE_ROOT_TEMPLATE.into();
        gate_c.revision = MEMCG_WHOLE_ROOT_GATE_C_REVISION.into();
        let (kernel, bytes) = WorkcheckpointKernel::MemcgStableV1.identity();
        gate_c.kernel.sha256 = kernel.into();
        gate_c.kernel.size_bytes = bytes;
        gate_c.rootfs.sha256 = MEMCG_WHOLE_ROOT_GATE_C_ROOTFS_SHA256.into();
        gate_c.rootfs.size_bytes = MEMCG_STABLE_ROOTFS_BYTES;
        gate_c.resources = ResourceShape {
            cpu_count: 2,
            memory_mib: 2048,
            disk_bytes: MEMCG_STABLE_ROOTFS_BYTES,
            host_memory_bytes: 3072 * 1024 * 1024,
        };
        gate_c.startup = Some(sandproof_controller_service::templates::TemplateStartup {
            env_vars: BTreeMap::default(),
            user: "ubuntu".into(),
            workdir: "/home/ubuntu".into(),
            argv: Vec::new(),
        });
        let pin_for = |template: &TemplateBinding| HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: "workspace-start".into(),
            max_branches: 2,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-whole-root-v1".try_into().unwrap()),
        };
        let gate_c_pin = pin_for(&gate_c);
        assert!(!check_persistent_unload_parent(Some(&gate_c_pin), &[], None, None).unwrap());
        assert!(
            check_persistent_unload_parent(
                Some(&gate_c_pin),
                &[],
                Some(&gate_c_pin),
                Some(&gate_c)
            )
            .unwrap()
        );

        for (revision, rootfs) in [
            (
                MEMCG_WHOLE_ROOT_GATE_C_V3_REVISION,
                MEMCG_WHOLE_ROOT_GATE_C_V3_ROOTFS_SHA256,
            ),
            (
                MEMCG_WHOLE_ROOT_GATE_C_SELECTED_SAVE_REVISION,
                MEMCG_WHOLE_ROOT_GATE_C_SELECTED_SAVE_ROOTFS_SHA256,
            ),
        ] {
            let mut new_gate_c = gate_c.clone();
            new_gate_c.revision = revision.into();
            let digest_mismatch_pin = pin_for(&new_gate_c);
            // Without hardcoded rootfs SHA lists, a matching canonical digest pin is accepted,
            // while a mismatched descriptor digest is rejected.
            assert!(
                check_persistent_unload_parent(
                    Some(&digest_mismatch_pin),
                    &[],
                    Some(&digest_mismatch_pin),
                    Some(&gate_c)
                )
                .is_err()
            );
            new_gate_c.rootfs.sha256 = rootfs.into();
            let new_pin = pin_for(&new_gate_c);
            assert!(
                check_persistent_unload_parent(
                    Some(&new_pin),
                    &[],
                    Some(&new_pin),
                    Some(&new_gate_c)
                )
                .unwrap()
            );
            assert!(
                check_persistent_unload_parent(
                    Some(&new_pin),
                    std::slice::from_ref(&gate_c_pin),
                    Some(&gate_c_pin),
                    Some(&gate_c)
                )
                .unwrap()
            );
            assert!(
                check_persistent_unload_parent(
                    Some(&new_pin),
                    &[],
                    Some(&gate_c_pin),
                    Some(&new_gate_c)
                )
                .is_err()
            );
            assert!(
                check_persistent_unload_parent(
                    Some(&new_pin),
                    &[],
                    Some(&gate_c_pin),
                    Some(&gate_c)
                )
                .is_err()
            );
        }

        let mut b_only = gate_c.clone();
        b_only.revision = MEMCG_WHOLE_ROOT_B_ONLY_V7_REVISION.into();
        b_only.rootfs.sha256 = MEMCG_WHOLE_ROOT_B_ONLY_V7_ROOTFS_SHA256.into();
        let b_pin = pin_for(&b_only);
        assert!(approved_hot_template(Some(&b_pin), Some(&b_only)).is_ok());
        assert!(
            check_persistent_unload_parent(
                Some(&b_pin),
                std::slice::from_ref(&gate_c_pin),
                Some(&gate_c_pin),
                Some(&gate_c),
            )
            .unwrap()
        );
        assert!(
            check_persistent_unload_parent(Some(&b_pin), &[], Some(&b_pin), Some(&b_only)).unwrap()
        );
        let mut non_whole_root = b_only.clone();
        non_whole_root.template_id = "workcheckpoint".into();
        let non_whole_root_pin = pin_for(&non_whole_root);
        assert!(
            check_persistent_unload_parent(
                Some(&non_whole_root_pin),
                &[],
                Some(&non_whole_root_pin),
                Some(&non_whole_root)
            )
            .is_err()
        );
        assert!(
            check_persistent_unload_parent(Some(&b_pin), &[], Some(&gate_c_pin), Some(&gate_c))
                .is_err()
        );

        assert!(
            check_persistent_unload_parent(None, &[], Some(&gate_c_pin), Some(&gate_c)).is_err()
        );
        let changed_pin = HotFanoutTemplate {
            checkpoint_id: "another-start".into(),
            ..gate_c_pin.clone()
        };
        assert!(
            check_persistent_unload_parent(
                Some(&changed_pin),
                &[],
                Some(&gate_c_pin),
                Some(&gate_c)
            )
            .is_err()
        );
        assert!(
            check_persistent_unload_parent(Some(&gate_c_pin), &[], Some(&gate_c_pin), None)
                .is_err()
        );
    }

    #[test]
    fn retained_boot_pin_selects_the_exact_original_descriptor() {
        let mut original = descriptor();
        original.template_id = "workcheckpoint".into();
        original.revision = "memcg-stable-v1".into();
        let (sha, bytes) = WorkcheckpointKernel::MemcgStableV1.identity();
        original.kernel.sha256 = sha.into();
        original.kernel.size_bytes = bytes;
        original.rootfs.sha256 = "1".repeat(64);
        original.rootfs.size_bytes = 10_737_418_240;
        original.resources = ResourceShape {
            cpu_count: 2,
            memory_mib: 2048,
            disk_bytes: 10_737_418_240,
            host_memory_bytes: 3072 * 1024 * 1024,
        };
        let old = HotFanoutTemplate {
            descriptor_digest: original.canonical_digest().unwrap(),
            checkpoint_id: "startup".into(),
            max_branches: 2,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-workspace".try_into().unwrap()),
        };
        let mut next = original.clone();
        next.revision = "memcg-prepare-observe-v1".into();
        next.rootfs.sha256 = "2".repeat(64);
        let new = HotFanoutTemplate {
            descriptor_digest: next.canonical_digest().unwrap(),
            ..old.clone()
        };
        assert_eq!(
            approved_deployment_template(Some(&new), std::slice::from_ref(&old), Some(&original))
                .unwrap(),
            Some(&old)
        );
        assert_eq!(
            approved_deployment_template(Some(&new), std::slice::from_ref(&old), Some(&next))
                .unwrap(),
            Some(&new)
        );
        assert_eq!(
            approved_deployment_template(Some(&old), std::slice::from_ref(&new), Some(&next))
                .unwrap(),
            Some(&new)
        );
        assert!(approved_deployment_template(Some(&old), &[], Some(&next)).is_err());
    }

    #[test]
    fn save_writer_rejects_another_approved_generation_with_the_same_checkpoint_pin() {
        use super::super::branch_control::BranchPinRequirement;

        let whole_root = |revision: &str, rootfs: &str| {
            let mut template = descriptor();
            template.template_id = MEMCG_WHOLE_ROOT_TEMPLATE.into();
            template.revision = revision.into();
            let (kernel, bytes) = WorkcheckpointKernel::MemcgStableV1.identity();
            template.kernel.sha256 = kernel.into();
            template.kernel.size_bytes = bytes;
            template.rootfs.sha256 = rootfs.into();
            template.rootfs.size_bytes = 10_737_418_240;
            template.resources = ResourceShape {
                cpu_count: 2,
                memory_mib: 2048,
                disk_bytes: 10_737_418_240,
                host_memory_bytes: 3072 * 1024 * 1024,
            };
            template.startup = Some(sandproof_controller_service::templates::TemplateStartup {
                env_vars: BTreeMap::default(),
                user: "ubuntu".into(),
                workdir: "/home/ubuntu".into(),
                argv: Vec::new(),
            });
            template
        };
        let v6 = whole_root("stable-memcg-capture-diag-v6", &"3".repeat(64));
        let v7 = whole_root("stable-memcg-b-only-v7", &"4".repeat(64));
        let checkpoint: sandproof_protocol::ResourceId = "workspace-start".try_into().unwrap();
        let protected_pin = |template: &TemplateBinding| HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: checkpoint.as_str().into(),
            max_branches: 4,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-whole-root-v1".try_into().unwrap()),
        };
        let (birth, retained) = (protected_pin(&v6), protected_pin(&v7));
        let writer = BranchPinRequirement::save(&checkpoint, retained.descriptor_digest);
        for (original_template, expected) in [(&v6, false), (&v7, true)] {
            let original_pin = approved_deployment_template(
                Some(&birth),
                std::slice::from_ref(&retained),
                Some(original_template),
            )
            .unwrap();
            assert_eq!(original_pin.unwrap().checkpoint_id, checkpoint.as_str());
            assert_eq!(
                original_pin.is_some_and(|pin| writer.matches(pin)),
                expected
            );
        }
    }

    #[test]
    fn memcg_legacy_mmio_requires_the_registered_descriptor_digest_and_scope() {
        let mut template = descriptor();
        template.template_id = "workcheckpoint".into();
        template.revision = "memcg-stable-v1".into();
        let kernel = WorkcheckpointKernel::MemcgStableV1;
        let (sha256, bytes) = kernel.identity();
        template.kernel.sha256 = sha256.into();
        template.kernel.size_bytes = bytes;
        template.rootfs.sha256 = "5".repeat(64);
        template.rootfs.size_bytes = 10_737_418_240;
        template.resources = ResourceShape {
            cpu_count: 2,
            memory_mib: 2048,
            disk_bytes: 10_737_418_240,
            host_memory_bytes: 3072 * 1024 * 1024,
        };
        let pin_for = |template: &TemplateBinding| HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: "workspace-start".into(),
            max_branches: 4,
            checkpoint_bootstrap: true,
            checkpoint_scope: Some("training-workspace".try_into().unwrap()),
        };
        let pin = pin_for(&template);
        let selected = approved_hot_template(Some(&pin), Some(&template)).unwrap();
        assert_eq!(
            workcheckpoint_boot(selected, Some(&template)).unwrap(),
            (true, Some(kernel))
        );
        assert!(approved_hot_template(None, Some(&template)).is_err());
        let unprotected = HotFanoutTemplate {
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
            ..pin.clone()
        };
        assert!(approved_hot_template(Some(&unprotected), Some(&template)).is_err());

        // Digest pin binds kernel, rootfs, revision, and envd_version dynamically
        // without hardcoded historical SHA-256 constants.
        let mut changed = template.clone();
        changed.kernel.path = "/other/kernel".into();
        assert!(workcheckpoint_boot(Some(&pin), Some(&changed)).is_err());
        assert!(approved_hot_template(Some(&pin), Some(&changed)).is_err());
        assert!(approved_hot_template(Some(&pin_for(&changed)), Some(&changed)).is_ok());

        // Whole-root template requires the exact training-whole-root-v1 scope.
        let mut whole = template.clone();
        whole.template_id = MEMCG_WHOLE_ROOT_TEMPLATE.into();
        whole.revision = "any-registered-revision".into();
        whole.rootfs.sha256 = "6".repeat(64);
        assert!(approved_hot_template(Some(&pin_for(&whole)), Some(&whole)).is_err());
        let whole_pin = HotFanoutTemplate {
            descriptor_digest: whole.canonical_digest().unwrap(),
            checkpoint_scope: Some(MEMCG_WHOLE_ROOT_SCOPE.try_into().unwrap()),
            ..pin_for(&whole)
        };
        assert!(approved_hot_template(Some(&whole_pin), Some(&whole)).is_ok());

        // Unrecognized kernel identity is rejected even if descriptor digest matches.
        let mut bad_kernel = template.clone();
        bad_kernel.kernel.sha256 = "a".repeat(64);
        assert!(approved_hot_template(Some(&pin_for(&bad_kernel)), Some(&bad_kernel)).is_err());
    }

    #[test]
    fn narrower_guest_and_checkpoint_limits_accept_pinned_envd_versions() {
        let mut template = descriptor();
        template.envd_version = "0.9.1".into();
        let pin = HotFanoutTemplate {
            descriptor_digest: template.canonical_digest().unwrap(),
            checkpoint_id: "trained".into(),
            max_branches: 4,
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
        };
        // No hardcoded envd_version == "0.9.0" lock; the canonical digest pins it.
        assert!(approved_hot_template(Some(&pin), Some(&template)).is_ok());
        for (checkpoint, count) in [("", 4), ("a/b", 4), ("trained", 0), ("trained", 65)] {
            let pin = HotFanoutTemplate {
                checkpoint_id: checkpoint.into(),
                max_branches: count,
                ..pin.clone()
            };
            assert!(!pin.is_valid());
        }
    }
}

#[cfg(test)]
#[path = "credentials_restore_tests.rs"]
mod restore_tests;

#[cfg(test)]
mod fork_target_tests {
    use super::*;
    use sandproof_controller_service::capture::{ForkLaunchTarget, FullCaptureWorkRequest};
    use sandproof_controller_service::templates::ResourceShape;
    use sandproof_protocol::lifecycle::{
        ContentDigest, OperationKey, SessionId, VmCompatibility, WritableDrive,
    };
    use sandproof_protocol::{
        ActionIdentity, LogicalActionId, OperationId, PROTOCOL_VERSION, ResourceId, ResourceKind,
        ResourceRef, SandboxId, TenantId, WorkAction,
    };

    fn sample_template() -> TemplateBinding {
        TemplateBinding {
            template_id: "base-agent".into(),
            revision: "v1".into(),
            owner: Some(1),
            kernel: TemplateArtifact {
                path: "/protected/vmlinux".into(),
                sha256: "a".repeat(64),
                size_bytes: 4096,
            },
            rootfs: TemplateArtifact {
                path: "/protected/rootfs".into(),
                sha256: "b".repeat(64),
                size_bytes: 1024 * 1024,
            },
            resources: ResourceShape {
                cpu_count: 2,
                memory_mib: 128,
                disk_bytes: 1024 * 1024,
                host_memory_bytes: 256 * 1024 * 1024,
            },
            envd_version: "0.9.0".into(),
            guest: None,
            startup: None,
        }
    }

    fn sample_workspace(seq: u64) -> InitialWorkspaceTarget {
        InitialWorkspaceTarget {
            create: OperationKey {
                deployment: "deployment".try_into().unwrap(),
                owner: "1".try_into().unwrap(),
                window: 1.try_into().unwrap(),
                sequence: seq.try_into().unwrap(),
            },
            session: format!("sandbox-{seq}").as_str().try_into().unwrap(),
            startup_deadline_ms: None,
        }
    }

    fn sample_fork_target(seq: u64, manifest_byte: u8) -> ForkLaunchTarget {
        let parent_resource = ResourceRef {
            kind: ResourceKind::Vm,
            id: ResourceId::try_from("vm-0123456789abcdef-1").unwrap(),
        };
        let compatibility = VmCompatibility {
            snapshot_format: 10,
            tool: ContentDigest::from_sha256([3; 32]),
            cpu: ContentDigest::from_sha256([2; 32]),
            devices: ContentDigest::from_sha256([4; 32]),
            image_configuration: ContentDigest::from_sha256([5; 32]),
            writable_drives: vec![WritableDrive {
                drive_id: ResourceId::try_from("rootfs").unwrap(),
                jail_relative_path: "rootfs.ext4".into(),
            }],
        };
        let work: FullCaptureWorkRequest = serde_json::from_value(serde_json::json!({
            "pause": {
                "binding": {
                    "operation": {
                        "protocol_version": sandproof_protocol::lifecycle::PROTOCOL_VERSION,
                        "node": {
                            "deployment_id": "deployment",
                            "node_id": "node-1",
                            "node_generation": 1
                        },
                        "session": "parent-1",
                        "key": {
                            "deployment": "deployment",
                            "owner": "1",
                            "window": 1,
                            "sequence": 1
                        },
                        "expected": {
                            "state": "version",
                            "version": 1
                        }
                    },
                    "source_incarnation": 1,
                    "capture": 1
                },
                "source_work_binding": ContentDigest::from_sha256([7; 32]),
                "node": {
                    "deployment_id": "deployment",
                    "node_id": "node-1",
                    "node_generation": 1
                },
                "source_resource": parent_resource.clone(),
                "source": {
                    "pid": 42,
                    "start_time_ticks": 99,
                    "boot_id": "01234567-89ab-cdef-0123-456789abcdef"
                }
            },
            "compatibility": compatibility,
            "state_bytes": 1024,
            "memory_bytes": 128 * 1_048_576,
            "disk_bytes": 1024 * 1024,
            "api_timeout_ms": 5_000,
            "worker_timeout_ms": 10_000
        }))
        .unwrap();
        let seal_action = WorkAction {
            identity: ActionIdentity {
                protocol_version: PROTOCOL_VERSION,
                owner: TenantId::try_from("tenant-1").unwrap(),
                sandbox: SandboxId::try_from("sb-0123456789abcdef-1").unwrap(),
                operation: OperationId::try_from("op-0123456789abcdef-1-1").unwrap(),
                epoch: 1,
                generation: 1,
                logical_action: LogicalActionId::try_from("effect-1").unwrap(),
                attempt: 0,
                resource: parent_resource,
            },
            command: core::EffectId::initial(core::Command::SealSnapshot {
                sandbox: core::SandboxId(1),
                epoch: 1,
                generation: 1,
                vm: core::VmId(1),
                workspace: core::FsId(1),
                snapshot: core::SnapshotId(1),
                manifest: core::SnapshotManifestRef {
                    digest: core::ManifestDigest(u64::from(manifest_byte)),
                },
            }),
        };
        ForkLaunchTarget {
            workspace: sample_workspace(seq),
            parent_session: SessionId::try_from("parent-1").unwrap(),
            parent_sandbox: core::SandboxId(1),
            work,
            manifest_digest: ContentDigest::from_sha256([manifest_byte; 32]),
            seal_action,
            work_binding: ContentDigest::from_sha256([9; 32]),
        }
    }

    #[test]
    fn fork_target_roundtrips_validates_and_enforces_mutual_exclusion() {
        let fork = sample_fork_target(2, 0xaa);
        assert!(fork.committed().branch_freeze().is_none());
        let target = LifecycleLaunchTarget::Fork(Box::new(fork.clone()));
        let options = CreateOptions {
            template: Some(sample_template()),
            ..CreateOptions::default()
        };

        // Valid generation 1, no hot fan-out pin.
        let secret = launch_secret(None, &target, 1, &"f".repeat(48), &options).unwrap();
        assert_eq!(secret.fork_target.as_ref(), Some(&fork));
        assert!(secret.restore_target.is_none());
        assert!(secret.hot_fanout.is_none());
        assert_eq!(secret.workspace.as_ref(), Some(&fork.workspace));
        assert!(validate_secret_record(&secret, 1));
        assert_eq!(
            secret.boot_template().unwrap().as_deref(),
            options.template.as_ref()
        );

        // Serde round-trip preserves exact fork_target.
        let json = serde_json::to_vec(&secret).unwrap();
        let decoded: GuestSecret = serde_json::from_slice(&json).unwrap();
        assert_eq!(decoded, secret);
        assert!(validate_secret_record(&decoded, 1));

        // generation != 1 rejected by both launch_targets and validate_secret_record.
        assert!(launch_targets(None, &target, 2).is_err());
        assert!(!validate_secret_record(&secret, 2));
        let mut wrong_gen = secret.clone();
        wrong_gen.generation = 2;
        assert!(!validate_secret_record(&wrong_gen, 2));

        // hot_fanout pin rejected by both launch_targets and validate_secret_record.
        let pin = HotFanoutTemplate {
            descriptor_digest: [7; 32],
            checkpoint_id: "cp-1".into(),
            max_branches: 2,
            checkpoint_bootstrap: false,
            checkpoint_scope: None,
        };
        assert!(launch_targets(Some(&pin), &target, 1).is_err());
        let mut with_pin = secret.clone();
        with_pin.hot_fanout = Some(pin);
        assert!(!validate_secret_record(&with_pin, 1));

        // restore_target combined with fork_target rejected.
        let restore: sandproof_controller_service::capture::RestoreLaunchTarget =
            serde_json::from_value(serde_json::json!({
                "original_workspace": sample_workspace(1),
                "generation": 1,
                "work_binding": ContentDigest::from_sha256([8; 32]),
            }))
            .unwrap();
        let mut with_restore = secret.clone();
        with_restore.restore_target = Some(restore);
        assert!(!validate_secret_record(&with_restore, 1));

        // has_lifecycle_launch_secret target check catches mismatch.
        assert!(check_lifecycle_launch_targets_match(&secret, None, &target, 1).is_ok());
        let different_fork = LifecycleLaunchTarget::Fork(Box::new(sample_fork_target(2, 0xbb)));
        assert!(check_lifecycle_launch_targets_match(&secret, None, &different_fork, 1).is_err());
        assert!(
            check_lifecycle_launch_targets_match(
                &secret,
                None,
                &LifecycleLaunchTarget::Unmanaged,
                1,
            )
            .is_err()
        );
    }
}
