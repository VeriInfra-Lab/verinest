//! Sole protected production host composition, reusing the original authority.
mod cache;
mod configuration;
mod receiver;
mod tls;

use super::{
    config::{application_config, node_configuration},
    preflight::{
        open_journal, preflight_journal_configuration, private_root_path, validate_config,
        validate_physical_storage,
    },
    reconcile::audit_host_inventory,
};
use cache::TemplateCache;
use configuration::HostConfig;
use sandproof_api::admission::RequestAdmission;
use sandproof_controller_service::{
    ControllerJournal, NeverCrash, application::ControllerApplication,
};
use sandproof_host_service::{DriverConfig, HostFacade};
use sandproof_internal::{InternalServer, Limits, ServerTls, read_protected};
use sandproof_node::{LinuxWorker, NodeHost, ProtectedHostEpochSource};
use sandproof_protocol::internal::NodeIdentity;
use std::{error::Error, io::Write, net::SocketAddr, path::Path, sync::Arc};
use tokio::sync::{oneshot, watch};

/// Derive template seal timeout from VM memory and deployment capacity
/// (floor `60s`, ceiling `300s`).
pub(super) fn scaled_template_seal_timeout(
    memory_mib: u32,
    max_active_global: u64,
) -> std::time::Duration {
    let mem_bonus_secs = u64::from(memory_mib / 1024).saturating_mul(5);
    let slot_bonus_secs = max_active_global / 4;
    let secs = 60_u64
        .saturating_add(mem_bonus_secs)
        .saturating_add(slot_bonus_secs)
        .min(300);
    std::time::Duration::from_secs(secs)
}

#[derive(serde::Serialize)]
struct HostAuditView<'a> {
    schema_version: u16,
    versions: sandproof_protocol::internal::ContractVersions,
    #[serde(flatten)]
    view: &'a sandproof_controller_service::LifecycleAudit,
}

const MAX_CONFIG_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug)]
struct DueWorkFailure(sandproof_controller_service::application::ApplicationError);
impl std::fmt::Display for DueWorkFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // ApplicationError is a closed payload-free category. Preserve that
        // exact category instead of treating every startup fault as Busy.
        write!(formatter, "host due-work admission failed: {:?}", self.0)
    }
}
impl Error for DueWorkFailure {}

/// Explicit operator action only. It creates new protected material, never
/// overwrites a registration and does not open or initialize the journal.
pub(crate) fn provision_bootstrap(path: &Path) -> Result<(), Box<dyn Error>> {
    let config = read_configuration(path)?;
    let (contract, _) = config.validate_static()?;
    let node = node_configuration(&config.native, contract.bounded);
    let source = ProtectedHostEpochSource::at(config.protected_bootstrap_path)?;
    let registration = source.provision(&config.inbox.node, &node)?;
    let mut output = std::io::stdout().lock();
    serde_json::to_writer(&mut output, &registration)?;
    writeln!(output)?;
    Ok(())
}

/// Explicit operator action to seal the base template Firecracker snapshot
/// into `native.template_snapshot_dir` and print its manifest JSON.
pub(crate) fn prewarm_template(path: &Path) -> Result<(), Box<dyn Error>> {
    let config = read_configuration(path)?;
    let (contract, _) = config.validate_static()?;
    let snapshot_dir = config
        .native
        .template_snapshot_dir
        .clone()
        .ok_or("native.template_snapshot_dir must be configured for prewarm-template")?;
    let node_config = node_configuration(&config.native, contract.bounded);
    let node = LinuxWorker::new(node_config)?;
    let seal_timeout =
        scaled_template_seal_timeout(config.native.memory_mib, config.native.max_active_global);
    let manifest = node.seal_base_template_snapshot(&snapshot_dir, seal_timeout)?;
    let mut output = std::io::stdout().lock();
    serde_json::to_writer(&mut output, &manifest)?;
    writeln!(output)?;
    Ok(())
}

/// First deployment only; never called by initialize/serve/restart recovery.
/// Quota activation/hardcap readback is the independently approved OS setup.
pub(crate) fn provision_capture_layout(path: &Path) -> Result<(), Box<dyn Error>> {
    let config = read_configuration(path)?;
    config.validate_static()?;
    sandbox_runtime::SnapshotLayout::initialize_material_project(
        &config.capture.layout_parent,
        *config.capture.layout_binding.as_bytes(),
        config.capture.material_project,
    )?;
    Ok(())
}

fn read_configuration(path: &Path) -> Result<HostConfig, Box<dyn Error>> {
    private_root_path(&std::env::current_exe()?)?;
    Ok(serde_json::from_slice(&read_protected(
        path,
        0,
        MAX_CONFIG_BYTES,
    )?)?)
}

/// Non-mutating online observation. No SQLite/VM lease, initialization,
/// recovery or local template material is opened by this command.
pub(crate) async fn observe_center(path: &Path) -> Result<(), Box<dyn Error>> {
    let config = read_configuration(path)?;
    config.validate_static()?;
    let view = config
        .artifact_source
        .client(config.inbox.node)?
        .readiness()
        .await?;
    let mut output = std::io::stdout().lock();
    serde_json::to_writer(&mut output, &view)?;
    writeln!(output)?;
    Ok(())
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RetireCacheRequest {
    cache: sandproof_internal::cache::CacheAvailability,
    version: sandproof_controller_service::CheckpointMaterialVersionKey,
}

pub(crate) async fn retire_checkpoint_cache(
    config: &Path,
    request: &Path,
) -> Result<(), Box<dyn Error>> {
    use sandbox_controller_core::maintenance::slots::HostSlotPhase;

    let config = read_configuration(config)?;
    let item: RetireCacheRequest = serde_json::from_slice(&read_protected(request, 0, 4096)?)?;
    let (contract, _) = config.validate_static()?;
    let preparation = config
        .checkpoint_preparation
        .as_ref()
        .ok_or("checkpoint material root is unavailable")?;
    private_root_path(&preparation.root)?;
    let digest = item.version.template.as_bytes();
    if item.cache.node != config.inbox.node
        || item.cache.revision != item.version.template_revision
        || item.version.scope.as_str() != sandproof_protocol::checkpoint::host::WHOLE_ROOT_SCOPE
        || &item.cache.digest != digest
        || config
            .checkpoint_save
            .as_ref()
            .is_some_and(|save| save.revision == item.cache.revision)
        || preparation
            .readers
            .iter()
            .any(|reader| reader.revision == item.cache.revision)
        || preparation
            .material_versions
            .iter()
            .any(|version| version.key.template.as_bytes() == digest)
    {
        return Err(
            "original cache is foreign or still used by protected host configuration".into(),
        );
    }
    validate_config(&config.native)?;
    preflight_journal_configuration(&config.native, &contract)?;
    let audit = ControllerJournal::audit_lifecycle_complete(
        &config.native.database,
        &config.native.namespace,
        &contract.bounded,
        &contract.maintenance,
        &config.inbox,
    )?;
    if audit.source_observation != config.source_observation {
        return Err("stored source observation limits do not match protected configuration".into());
    }
    let node_config = node_configuration(&config.native, contract.bounded.clone());
    let _physical = validate_physical_storage(&config.native, &node_config)?;
    let protected_descriptors = protected_cache_descriptors(&config, &node_config)?;
    let node = LinuxWorker::new(node_config)?;
    let source = ProtectedHostEpochSource::at(config.protected_bootstrap_path.clone())?;
    if config.inbox.host_epoch.as_ref()
        != Some(&node.host_epoch_registration(&source, &config.inbox.node)?)
    {
        return Err("stored host bootstrap registration does not match protected material".into());
    }
    let mut journal = open_journal(
        config.native.database.clone(),
        &config.native.namespace,
        &contract,
    )?;
    audit_host_inventory(&node, &journal)?;
    if node
        .host_slot_inventory()?
        .iter()
        .any(|(_, phase)| *phase != HostSlotPhase::Free)
        || journal
            .host_slot_inventory()?
            .iter()
            .any(|(_, phase)| *phase != HostSlotPhase::Free)
        || !journal.uncertain_actions()?.is_empty()
    {
        return Err("the original host still owns live or uncertain work".into());
    }
    config
        .artifact_source
        .client(config.inbox.node.clone())?
        .read_cache_cutoff(&item.cache)
        .await?;
    // The original lease still binds the immutable pin set. An idle host may
    // retire a copy approved by a historical pin if no active dependency uses it.
    let receipt = cache::retirement::release(
        &config.template_cache,
        &mut journal,
        &preparation.root,
        &item.cache,
        &protected_descriptors,
        |journal| {
            journal.retire_checkpoint_material_version(&preparation.root, &item.version)?;
            Ok(())
        },
    )?;
    serde_json::to_writer(std::io::stdout().lock(), &receipt)?;
    Ok(())
}

fn protected_cache_descriptors(
    config: &HostConfig,
    node_config: &sandproof_node::NodeConfig,
) -> Result<Vec<[u8; 32]>, Box<dyn Error>> {
    let mut descriptors = Vec::new();
    if let Some(save) = &config.checkpoint_save {
        descriptors.extend([
            save.template.into_bytes(),
            save.local_descriptor_digest.into_bytes(),
        ]);
    }
    if let Some(preparation) = &config.checkpoint_preparation {
        descriptors.extend(
            preparation
                .readers
                .iter()
                .map(|reader| reader.descriptor.into_bytes()),
        );
    }
    if let Some(catalog) = &config.native.templates {
        for template in &catalog.templates {
            if template
                .kernel
                .path
                .starts_with(&config.template_cache.root)
                || template
                    .rootfs
                    .path
                    .starts_with(&config.template_cache.root)
            {
                return Err("a protected native template uses the managed cache".into());
            }
            descriptors.push(
                template
                    .canonical_digest()
                    .map_err(|_| "invalid protected native template descriptor")?,
            );
        }
    }
    if node_config.rootfs.starts_with(&config.template_cache.root)
        || node_config.kernel.starts_with(&config.template_cache.root)
        || config
            .protected_bootstrap_path
            .starts_with(&config.template_cache.root)
    {
        return Err("the protected host bootstrap uses the managed cache".into());
    }
    Ok(descriptors)
}

/// Explicit provisioning; neither normal service startup nor audit may create
/// missing authority or replace an older experimental format.
pub(crate) fn initialize(path: &Path) -> Result<(), Box<dyn Error>> {
    let config = read_configuration(path)?;
    let (contract, _) = config.validate_static()?;
    validate_config(&config.native)?;
    preflight_journal_configuration(&config.native, &contract)?;
    config.internal.tls.load()?;
    let node_config = node_configuration(&config.native, contract.bounded.clone());
    let _physical = validate_physical_storage(&config.native, &node_config)?;
    let node = LinuxWorker::new(node_config)?;
    let source = ProtectedHostEpochSource::at(config.protected_bootstrap_path.clone())?;
    let registration = node.host_epoch_registration(&source, &config.inbox.node)?;
    if config.inbox.host_epoch.as_ref() != Some(&registration) {
        return Err(
            "explicit host bootstrap registration does not match protected material".into(),
        );
    }
    let mut journal = open_journal(
        config.native.database.clone(),
        &config.native.namespace,
        &contract,
    )?;
    audit_host_inventory(&node, &journal)?;
    journal.initialize_lifecycle_inbox(config.inbox, config.source_observation, &mut NeverCrash)?;
    Ok(())
}

/// Original verified database view plus the original offline node lease/layout
/// validation. This command does not recover, expire, checkpoint or establish
/// complete physical ownership; the actual per-resource observer owns that.
pub(crate) fn audit(path: &Path) -> Result<(), Box<dyn Error>> {
    let config = read_configuration(path)?;
    let (contract, _) = config.validate_static()?;
    validate_config(&config.native)?;
    let view = ControllerJournal::audit_lifecycle_complete(
        &config.native.database,
        &config.native.namespace,
        &contract.bounded,
        &contract.maintenance,
        &config.inbox,
    )?;
    if view.source_observation != config.source_observation {
        return Err("stored source observation limits do not match protected configuration".into());
    }
    let observation =
        LinuxWorker::inspect_existing(node_configuration(&config.native, contract.bounded))?;
    let source = ProtectedHostEpochSource::at(config.protected_bootstrap_path)?;
    if config.inbox.host_epoch.as_ref()
        != Some(&observation.host_epoch_registration(&source, &config.inbox.node)?)
    {
        return Err("stored host bootstrap registration does not match protected material".into());
    }
    observation.host_slot_inventory()?;
    let mut output = std::io::stdout().lock();
    serde_json::to_writer(
        &mut output,
        &HostAuditView {
            schema_version: 2,
            versions: sandproof_protocol::internal::ContractVersions::current(),
            view: &view,
        },
    )?;
    writeln!(output)?;
    Ok(())
}

struct ActivatedHost {
    receiver: receiver::RegisteredHost,
    templates: Arc<TemplateCache>,
    driver: DriverConfig,
    worker: Arc<LinuxWorker>,
    prewarm_pool_size: u32,
    node: NodeIdentity,
    bind: SocketAddr,
    tls: ServerTls,
    limits: Limits,
    center_peer: sandproof_internal::lifecycle::CenterPeerRegistration,
}

fn application(
    config: &HostConfig,
    journal: ControllerJournal,
    node: Arc<LinuxWorker>,
    physical: sandproof_node::PhysicalProfileLease,
    disk_bytes: u64,
) -> Result<Arc<ControllerApplication<NodeHost>>, Box<dyn Error>> {
    let managed = application_config(&config.native, disk_bytes)?;
    let original_epoch = journal.host_epoch_requirement()?;
    let host = NodeHost::from_shared_worker(node, physical, std::env::current_exe()?)
        .with_host_epoch_source(ProtectedHostEpochSource::at(
            config.protected_bootstrap_path.clone(),
        )?)
        .with_capture_settings(&config.capture, &original_epoch)?;
    let application = ControllerApplication::with_templates(
        journal,
        host,
        managed,
        config
            .native
            .templates
            .clone()
            .ok_or("missing original template catalog")?,
    )
    .map_err(|_| "invalid original templates")?;
    Ok(Arc::new(application))
}

fn register_checkpoint_preparation(
    config: &HostConfig,
    application: &ControllerApplication<NodeHost>,
) -> Result<(), Box<dyn Error>> {
    if let Some(preparation) = &config.checkpoint_preparation {
        private_root_path(&preparation.root)?;
        application
            .upgrade_checkpoint_preparations(&preparation.root)
            .map_err(|_| "failed to upgrade the registered checkpoint material root")?;
        let mut revisions = std::collections::HashSet::new();
        if (!preparation.material_versions.is_empty() && preparation.readers.is_empty())
            || preparation.readers.len() > 32
            || preparation.readers.iter().any(|reader| {
                *reader.runtime.as_bytes() == [0; 32] || !revisions.insert(&reader.revision)
            })
        {
            return Err("invalid trusted checkpoint carrier reader registration".into());
        }
        for version in &preparation.material_versions {
            application
                .register_checkpoint_material_version(&preparation.root, version)
                .map_err(|_| "failed to register a protected checkpoint material version")?;
        }
    }
    Ok(())
}

fn configure_application_budgets(
    config: &HostConfig,
    hot_branch_limits: Option<sandproof_controller_service::application::HostBranchLimits>,
    application: &ControllerApplication<NodeHost>,
) -> Result<(), Box<dyn Error>> {
    if let Some(limits) = hot_branch_limits {
        application
            .configure_host_branching(limits)
            .map_err(|_| "failed to establish original host branching budget")?;
    }
    if let Some(saved) = &config.checkpoint_save {
        application
            .configure_checkpoint_materials(
                &saved.root,
                sandproof_controller_service::HostCheckpointMaterialLimits {
                    max_checkpoints: saved.max_checkpoints.get(),
                    max_bytes: saved.max_bytes.get(),
                },
            )
            .map_err(|_| "failed to establish original checkpoint material budget")?;
    }
    register_checkpoint_preparation(config, application)
}

fn collect_running_sessions(
    audit: &sandproof_controller_service::LifecycleAudit,
) -> Vec<(String, u64)> {
    let running_sandboxes: std::collections::BTreeMap<_, _> = audit
        .native
        .iter()
        .filter(|entry| entry.phase == sandbox_controller_core::Phase::Running && !entry.terminal)
        .map(|entry| (entry.sandbox, entry.generation))
        .collect();
    let mut sessions = std::collections::BTreeMap::new();
    for op in &audit.operations {
        if op.current
            && !op.terminal
            && let Some(generation) = op
                .local
                .and_then(|local| running_sandboxes.get(&local.sandbox).copied())
        {
            sessions.insert(
                op.binding.session.as_protocol_id().as_str().to_owned(),
                generation,
            );
        }
    }
    sessions.into_iter().collect()
}

fn assemble(path: &Path) -> Result<ActivatedHost, Box<dyn Error>> {
    let config = read_configuration(path)?;
    let (contract, driver) = config.validate_static()?;
    let disk_bytes = validate_config(&config.native)?;
    preflight_journal_configuration(&config.native, &contract)?;
    // The read-only original snapshot must find CURRENT authority and the
    // exact explicitly provisioned inbox BEFORE any activating constructor.
    let audit = ControllerJournal::audit_lifecycle_complete(
        &config.native.database,
        &config.native.namespace,
        &contract.bounded,
        &contract.maintenance,
        &config.inbox,
    )?;
    if audit.source_observation != config.source_observation {
        return Err("stored source observation limits do not match protected configuration".into());
    }
    let tls = config.internal.tls.load()?;
    let center_peer = config
        .internal
        .tls
        .center_registration(config.inbox.center.clone(), config.inbox.node.clone())?;
    let limits = config.internal.limits()?;
    let node_config = node_configuration(&config.native, contract.bounded.clone());
    let physical = validate_physical_storage(&config.native, &node_config)?;
    sandbox_runtime::configure_bundle_cache_capacity_for_retention(usize::from(
        config.inbox.max_sessions,
    ));
    let node = Arc::new(LinuxWorker::new(node_config)?);
    let journal = open_journal(
        config.native.database.clone(),
        &config.native.namespace,
        &contract,
    )?;
    if journal.build_retry_config()?.is_some() || journal.has_template_registry()? {
        return Err("host cannot adopt a removed local build or publication authority".into());
    }
    if journal
        .registered_host_branching()?
        .is_some_and(|original| Some(original) != contract.hot_branch_limits)
    {
        return Err(
            "original host branching budget differs from protected startup configuration".into(),
        );
    }
    audit_host_inventory(&node, &journal)?;
    let application = application(&config, journal, Arc::clone(&node), physical, disk_bytes)?;
    // Re-establish against the registration already stored by initialize.
    // Reading today's file is never permission to replace that registration.
    application.check_lifecycle_authority(&config.inbox)?;
    application.check_lifecycle_source_observations(&config.source_observation)?;
    application.establish_lifecycle_host_epoch()?;
    configure_application_budgets(&config, contract.hot_branch_limits, &application)?;
    // Register due termination/revocation in short transactions only. Slow
    // recovery belongs to the bounded per-session driver after assembly; one
    // unknown or large VM must not delay every other session's control path.
    application.accept_due_work().map_err(DueWorkFailure)?;
    let mode2_winner_cleaner = DynamicMode2WinnerCleaner::for_host(
        Arc::clone(&application),
        config.native.chroot_base.clone(),
        &config.native.firecracker,
        config.native.namespace.clone(),
    )?;
    let facade = HostFacade::new(
        Arc::clone(&application),
        contract.transfers.clone(),
        RequestAdmission::new(config.data_requests(&contract))?,
    )?
    .with_mode2_winner_cleaner(Arc::new(mode2_winner_cleaner));
    let running_sessions = collect_running_sessions(&audit);
    let boot_now_ms = sandproof_host_service::data_gateway::current_unix_ms();
    if boot_now_ms > 0 {
        facade
            .activity()
            .adopt_running_sandboxes_with_generations(&running_sessions, boot_now_ms);
    }
    let templates = Arc::new(TemplateCache::open(
        config.template_cache.clone(),
        config.inbox.node.clone(),
        config.artifact_source.client(config.inbox.node.clone())?,
        facade.lifecycle(),
    )?);
    let receiver = receiver::RegisteredHost {
        facade,
        templates: Arc::clone(&templates),
        compute: driver.compute,
        node: config.inbox.node.clone(),
        retention_slots: config.inbox.max_sessions,
        native_namespace: config.native.namespace.clone(),
        checkpoint_save: config.checkpoint_save,
        checkpoint_preparation: config.checkpoint_preparation,
    };
    Ok(ActivatedHost {
        receiver,
        templates,
        driver,
        worker: node,
        prewarm_pool_size: config.native.prewarm_pool_size,
        node: config.inbox.node,
        bind: config.internal.bind,
        tls,
        limits,
        center_peer,
    })
}

const BRANCHD_CONTROL_VSOCK_PORT: u16 = 770;
const HOT_FANOUT_VSOCK_NAME: &str = "fanout.vsock";

/// Dynamically resolves the target VM's protected `fanout.vsock` inside its
/// Firecracker jail root (`<chroot_base>/<firecracker>/vm-<ns>-<vm>/root/fanout.vsock`)
/// and delegates Mode 2 winner unregistration to [`BranchdControlWinnerCleaner`].
struct DynamicMode2WinnerCleaner<H: sandproof_controller_service::application::ControllerHost> {
    app: Arc<ControllerApplication<H>>,
    chroot_base: std::path::PathBuf,
    firecracker_name: String,
    namespace: String,
    vsock_port: u16,
    observed_vms: std::sync::Mutex<std::collections::BTreeMap<String, u64>>,
}

impl<H: sandproof_controller_service::application::ControllerHost> DynamicMode2WinnerCleaner<H> {
    fn for_host(
        app: Arc<ControllerApplication<H>>,
        chroot_base: std::path::PathBuf,
        firecracker: &Path,
        namespace: String,
    ) -> Result<Self, Box<dyn Error>> {
        let firecracker_name = firecracker
            .file_name()
            .and_then(|name| name.to_str())
            .filter(|name| !name.is_empty())
            .ok_or("invalid firecracker executable name for mode2 winner cleaner")?
            .to_owned();
        Ok(Self {
            app,
            chroot_base,
            firecracker_name,
            namespace,
            vsock_port: BRANCHD_CONTROL_VSOCK_PORT,
            observed_vms: std::sync::Mutex::new(std::collections::BTreeMap::new()),
        })
    }

    fn resolve_socket_path(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
        promote_key: &str,
    ) -> Result<std::path::PathBuf, sandproof_host_service::Mode2WinnerCleanupError> {
        let key = format!("{}:{promote_key}", session.as_protocol_id().as_str());
        let cached = self
            .observed_vms
            .lock()
            .map_err(|_| sandproof_host_service::Mode2WinnerCleanupError::Unavailable)?
            .get(&key)
            .copied();
        let vm_id = match cached {
            Some(vm) => vm,
            None => match self.app.promote_target_vm(promote_key) {
                Ok(Some(vm)) => vm,
                Ok(None) => {
                    self.app
                        .resolve_lifecycle_session_current_vm(session)
                        .map_err(|_| sandproof_host_service::Mode2WinnerCleanupError::Unavailable)?
                        .0
                }
                Err(_) => {
                    return Err(sandproof_host_service::Mode2WinnerCleanupError::Unavailable);
                }
            },
        };
        let runtime_id =
            NodeHost::checkpoint_runtime_id(&self.namespace, sandbox_controller_core::VmId(vm_id));
        Ok(self
            .chroot_base
            .join(&self.firecracker_name)
            .join(runtime_id)
            .join("root")
            .join(HOT_FANOUT_VSOCK_NAME))
    }
}

impl<H: sandproof_controller_service::application::ControllerHost + Send + Sync + 'static>
    sandproof_host_service::Mode2WinnerCleaner for DynamicMode2WinnerCleaner<H>
{
    fn observe_target_vm(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
        promote_key: &str,
        vm_id: u64,
    ) {
        if let Ok(mut map) = self.observed_vms.lock() {
            let key = format!("{}:{promote_key}", session.as_protocol_id().as_str());
            map.insert(key, vm_id);
        }
    }

    fn forget_target_vm(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
        promote_key: &str,
    ) {
        if let Ok(mut map) = self.observed_vms.lock() {
            let key = format!("{}:{promote_key}", session.as_protocol_id().as_str());
            map.remove(&key);
        }
    }

    fn delete_mode2_winner(
        &self,
        target: &sandproof_host_service::Mode2WinnerTarget,
    ) -> Result<(), sandproof_host_service::Mode2WinnerCleanupError> {
        let socket_path = self.resolve_socket_path(&target.session, &target.promote_key)?;
        sandproof_host_service::BranchdControlWinnerCleaner::new(socket_path)
            .with_vsock_port(self.vsock_port)
            .delete_mode2_winner(target)?;
        self.forget_target_vm(&target.session, &target.promote_key);
        Ok(())
    }
}

struct PrewarmPoolAdapter {
    worker: Arc<LinuxWorker>,
}

impl sandproof_host_service::PrewarmPoolPort for PrewarmPoolAdapter {
    fn snapshot(&self) -> sandproof_node::PrewarmPoolSnapshot {
        self.worker.prewarm_snapshot()
    }

    fn free_exec_slots(&self) -> u32 {
        self.worker.free_execution_slots()
    }

    fn spawn_one_fresh(&self) -> Result<(), String> {
        self.worker
            .create_fresh_prewarm_shell()
            .map_err(|error| error.to_string())
    }

    fn trim_one_excess(&self) -> Result<bool, String> {
        self.worker
            .trim_excess_prewarm_shell()
            .map_err(|error| error.to_string())
    }

    fn reclaim_all_unbound(&self) -> Result<u32, String> {
        self.worker
            .reclaim_idle_ready_shells_on_shutdown()
            .map_err(|error| error.to_string())
    }
}

/// Internal HTTPS and autonomous recovery share the same original application
/// and non-waiting work gate. Service shutdown is not a VM-destroy operation.
pub(crate) async fn serve(path: &Path) -> Result<(), Box<dyn Error>> {
    let host = assemble(path)?;
    if crate::restore_freeze_evidence_enabled() {
        receiver::start_restore_freeze_evidence();
    }
    let lifecycle = host.receiver.facade.lifecycle();
    let server = InternalServer::new(host.tls, host.node, host.limits, host.receiver)
        .with_center_peer(host.center_peer)?;
    let listener = tokio::net::TcpListener::bind(host.bind).await?;
    let (stop_server, server_shutdown) = oneshot::channel();
    let (stop_driver, driver_shutdown) = watch::channel(false);
    let (stop_prewarm, prewarm_shutdown) = watch::channel(false);
    let server_work = server.serve(listener, server_shutdown);
    let driver_work =
        lifecycle.run_driver(host.driver, Arc::clone(&host.templates), driver_shutdown);
    let prewarm_enabled = host.prewarm_pool_size > 0;
    let prewarm_wakeup = Arc::new(tokio::sync::Notify::new());
    let prewarm_port = if prewarm_enabled {
        let w = Arc::clone(&prewarm_wakeup);
        host.worker
            .set_prewarm_wakeup(Arc::new(move || w.notify_one()));
        Some(Arc::new(PrewarmPoolAdapter {
            worker: Arc::clone(&host.worker),
        }))
    } else {
        None
    };
    let prewarm_work = async move {
        match prewarm_port {
            Some(port) => {
                sandproof_host_service::run_prewarm_driver(
                    port,
                    sandproof_host_service::PrewarmDriverConfig::default(),
                    prewarm_wakeup,
                    prewarm_shutdown,
                )
                .await;
            }
            None => std::future::pending().await,
        }
    };
    tokio::pin!(server_work, driver_work, prewarm_work);
    let (result, finished) = tokio::select! {
        result = &mut server_work => (result.map_err(|error| Box::new(error) as Box<dyn Error>), 0),
        result = &mut driver_work => (result.map_err(|_| "original host driver halted".into()), 1),
        result = shutdown_signal() => (result, 2),
        () = &mut prewarm_work => (Err("prewarm driver halted unexpectedly".into()), 3),
    };
    let _ = stop_driver.send(true);
    let _ = stop_server.send(());
    // Join server and lifecycle driver BEFORE stopping the prewarm pool so no
    // in-flight Create claims or deletes against a shutting-down prewarm pool.
    let server_result = if finished == 0 {
        Ok(())
    } else {
        server_work
            .await
            .map_err(|error| Box::new(error) as Box<dyn Error>)
    };
    let driver_result = if finished == 1 {
        Ok(())
    } else {
        driver_work
            .await
            .map_err(|_| "original host driver halted".into())
    };
    let _ = stop_prewarm.send(true);
    let prewarm_result: Result<(), Box<dyn Error>> = if prewarm_enabled && finished != 3 {
        prewarm_work.await;
        Ok(())
    } else {
        Ok(())
    };
    let cache_result = host.templates.drain().await;
    // A sibling error cannot skip actual cache-worker drain or its lease.
    result
        .and(server_result)
        .and(driver_result)
        .and(prewarm_result)
        .and(cache_result)
}

async fn shutdown_signal() -> Result<(), Box<dyn Error>> {
    let mut terminate = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())?;
    tokio::select! {
        result = tokio::signal::ctrl_c() => result?,
        _ = terminate.recv() => {},
    }
    Ok(())
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "shared original application fixture"
)]
#[path = "../../../controller/service/tests/support/lifecycle_application.rs"]
mod mode2_test_lifecycle;

#[cfg(test)]
mod mode2_cleaner_tests {
    use super::*;
    use sandproof_api::admission::RequestAdmission;
    use sandproof_controller_service::capture::SourceProcessIdentity;
    use sandproof_data_transport::TransferLimits;
    use sandproof_host_service::Mode2WinnerCleaner;
    use sandproof_internal::promote::{HostPromoteCall, HostPromotePhase};
    use sandproof_protocol::lifecycle::{
        ContentDigest, LifecycleAccessIdentity, PROMOTE_DIFF_FORMAT_VERSION, PROTOCOL_VERSION,
        PromoteDiffManifest, PublicPromoteState,
    };
    use sha2::{Digest, Sha256};
    use std::io::{Read, Write};
    use std::os::unix::net::UnixListener;
    use std::sync::Mutex;

    fn spawn_branchd_unregister_server(sock_path: &Path) -> std::thread::JoinHandle<()> {
        let listener = UnixListener::bind(sock_path).unwrap();
        std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut line = Vec::new();
            let mut byte = [0u8; 1];
            loop {
                stream.read_exact(&mut byte).unwrap();
                line.push(byte[0]);
                if byte[0] == b'\n' {
                    break;
                }
            }
            assert_eq!(
                line,
                format!("CONNECT {BRANCHD_CONTROL_VSOCK_PORT}\n").as_bytes()
            );
            stream
                .write_all(format!("OK {BRANCHD_CONTROL_VSOCK_PORT}\n").as_bytes())
                .unwrap();
            stream.flush().unwrap();
            let mut len_buf = [0u8; 4];
            stream.read_exact(&mut len_buf).unwrap();
            let mut body = vec![0u8; u32::from_be_bytes(len_buf) as usize];
            stream.read_exact(&mut body).unwrap();
            let req: serde_json::Value = serde_json::from_slice(&body).unwrap();
            assert_eq!(
                req,
                serde_json::json!({"op": "unregister_branch", "branch_id": "7"})
            );
            let reply =
                serde_json::to_vec(&serde_json::json!({"ok": true, "removed": true})).unwrap();
            let len = u32::try_from(reply.len()).unwrap();
            stream.write_all(&len.to_be_bytes()).unwrap();
            stream.write_all(&reply).unwrap();
            stream.flush().unwrap();
        })
    }

    fn test_promote_facade(
        app: Arc<ControllerApplication<super::mode2_test_lifecycle::fixture::TestHost>>,
        cleaner: Arc<DynamicMode2WinnerCleaner<super::mode2_test_lifecycle::fixture::TestHost>>,
    ) -> HostFacade<super::mode2_test_lifecycle::fixture::TestHost> {
        HostFacade::new(
            app,
            TransferLimits {
                file_upload_bytes: 8 * 1024 * 1024,
                file_download_bytes: 8 * 1024 * 1024,
                command_input_bytes: 1024 * 1024,
                rpc_request_bytes: 64 * 1024,
                rpc_response_bytes: 1024 * 1024,
                max_transfers: 8,
                max_transfers_per_vm: 4,
                control_reserve: 1,
                request_idle_seconds: 5,
                file_idle_seconds: 10,
                write_idle_seconds: 5,
            },
            Arc::new(RequestAdmission::default()),
        )
        .unwrap()
        .with_mode2_winner_cleaner(cleaner)
    }

    fn test_empty_diff_digest() -> ContentDigest {
        let empty_manifest = PromoteDiffManifest {
            format_version: PROMOTE_DIFF_FORMAT_VERSION,
            ops: Vec::new(),
        };
        ContentDigest::from_sha256(Sha256::digest(empty_manifest.canonical_bytes()).into())
    }

    fn setup_mode2_test_app(
        db_path: &Path,
    ) -> (
        Arc<ControllerApplication<super::mode2_test_lifecycle::fixture::TestHost>>,
        sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        sandproof_protocol::lifecycle::LifecycleAccessIdentity,
        sandbox_controller_core::VmId,
    ) {
        use super::mode2_test_lifecycle as test_lifecycle;
        let state = Arc::new(Mutex::new(test_lifecycle::fixture::State {
            epoch: test_lifecycle::fixture::TestEpoch::Matching,
            source: Some(SourceProcessIdentity {
                pid: 1234,
                start_time_ticks: 5678,
                boot_id: "fixture-boot".into(),
            }),
            ..test_lifecycle::fixture::State::default()
        }));
        let app = Arc::new(test_lifecycle::application(db_path, state, true));
        let create = test_lifecycle::request();
        let context = test_lifecycle::context();
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        test_lifecycle::advance(&app).unwrap();
        let access = LifecycleAccessIdentity {
            protocol_version: PROTOCOL_VERSION,
            center: create.center.clone(),
            node: create.request.binding.node.clone(),
            session: create.request.binding.session.clone(),
            operation: create.request.binding.key.clone(),
            accepted_version: create.accepted_version,
            incarnation: 101.try_into().unwrap(),
        };
        let (permit, _) = app
            .lifecycle_data_authorization(
                &access,
                &context,
                sandproof_controller_service::application::DataKind::FileWrite,
            )
            .unwrap();
        let vm_id = permit.target.vm;
        drop(permit);
        (app, create, access, vm_id)
    }

    #[tokio::test]
    async fn dynamic_cleaner_resolves_fanout_vsock_and_settles_promote() {
        let dir = tempfile::tempdir().unwrap();
        let (app, create, access, vm_id) = setup_mode2_test_app(&dir.path().join("db"));
        let context = super::mode2_test_lifecycle::context();

        let namespace = "0123456789abcdef".to_owned();
        let chroot_base = dir.path().join("jails");
        let fc_path = Path::new("/usr/bin/firecracker");
        let runtime_id = NodeHost::checkpoint_runtime_id(&namespace, vm_id);
        let sock_dir = chroot_base
            .join("firecracker")
            .join(&runtime_id)
            .join("root");
        std::fs::create_dir_all(&sock_dir).unwrap();
        let server = spawn_branchd_unregister_server(&sock_dir.join(HOT_FANOUT_VSOCK_NAME));

        let cleaner = Arc::new(
            DynamicMode2WinnerCleaner::for_host(Arc::clone(&app), chroot_base, fc_path, namespace)
                .unwrap(),
        );
        // Unobserved unknown session fails closed instead of falling back.
        let unknown_target = sandproof_host_service::Mode2WinnerTarget {
            session: "unknown-session".try_into().unwrap(),
            promote_key: "unknown-session:1:1".to_owned(),
            winner_branch_id: 7,
            winner_snapshot_id: 9,
            mode1_commit_version: 2,
            allow_already_removed: false,
        };
        assert_eq!(
            cleaner.delete_mode2_winner(&unknown_target),
            Err(sandproof_host_service::Mode2WinnerCleanupError::Unavailable)
        );

        let facade = test_promote_facade(app, cleaner);
        let empty_digest = test_empty_diff_digest();
        let pin_call = HostPromoteCall {
            node: create.request.binding.node.clone(),
            session: create.request.binding.session.clone(),
            key: create.request.binding.key.clone(),
            phase: HostPromotePhase::PinAndApply {
                access,
                winner_branch_id: 7,
                winner_snapshot_id: 9,
                expected_accepted_version: create.accepted_version,
                diff_digest: empty_digest,
                diff_bytes: 0,
                diff_manifest: None,
            },
        };
        let pin_reply = facade
            .drive_promote(pin_call, context.clone(), |_| {})
            .await
            .unwrap();
        assert_eq!(pin_reply.view.state, PublicPromoteState::Mode1Applying);

        let commit_call = HostPromoteCall {
            node: create.request.binding.node.clone(),
            session: create.request.binding.session.clone(),
            key: create.request.binding.key.clone(),
            phase: HostPromotePhase::CommitAndSettle {
                mode1_commit_version: 2,
                diff_digest: empty_digest,
                diff_bytes: 0,
            },
        };
        let settle_reply = facade
            .drive_promote(commit_call, context, |_| {})
            .await
            .unwrap();
        assert_eq!(settle_reply.view.state, PublicPromoteState::Settled);
        assert!(!settle_reply.view.winner_pinned_mode2);
        server.join().unwrap();
    }

    fn seed_mode1_committed_promote(
        app: &ControllerApplication<super::mode2_test_lifecycle::fixture::TestHost>,
        create: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        vm_id: sandbox_controller_core::VmId,
    ) -> (String, sandproof_protocol::lifecycle::ContentDigest) {
        let empty_digest = test_empty_diff_digest();
        let digest_bytes = *empty_digest.as_bytes();
        let promote_key = sandproof_protocol::lifecycle::format_promote_key(
            &create.request.binding.session,
            &create.request.binding.key,
        );
        app.promote_pin_winner_with_digest(&promote_key, 7, 9, digest_bytes, 0)
            .unwrap();
        app.promote_begin_mode1_apply_checked(&promote_key, digest_bytes, 0)
            .unwrap();
        app.promote_mark_diff_applied(&promote_key, digest_bytes, 0)
            .unwrap();
        app.promote_commit_verified_mode1(&promote_key, 2, digest_bytes, 0)
            .unwrap();
        app.record_promote_target_vm(&promote_key, vm_id.0).unwrap();
        (promote_key, empty_digest)
    }

    fn running_create_intent() -> sandproof_protocol::lifecycle::AcceptedLifecycleIntent {
        use super::mode2_test_lifecycle as test_lifecycle;
        use sandproof_protocol::lifecycle::{
            ExpectedSession, LifecycleOperation, OperationBinding, OperationKey, RetentionBinding,
        };
        let mut create = test_lifecycle::request();
        create.request.binding.session = "sandbox-1".try_into().unwrap();
        create.retention = RetentionBinding {
            slot: 1,
            window: 1.try_into().unwrap(),
        };
        create.request.binding = OperationBinding {
            protocol_version: PROTOCOL_VERSION,
            node: create.request.binding.node.clone(),
            session: "sandbox-1".try_into().unwrap(),
            key: OperationKey {
                deployment: create.request.binding.node.deployment_id.clone(),
                owner: "account-alpha".try_into().unwrap(),
                window: 1.try_into().unwrap(),
                sequence: 1.try_into().unwrap(),
            },
            expected: ExpectedSession::Absent,
        };
        create.request.operation = LifecycleOperation::Create {
            create: test_lifecycle::fixture::request().create,
            target_incarnation: 101.try_into().unwrap(),
            fork_source: None,
        };
        create
    }

    struct SeededPromoteFixture {
        create: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        vm_id: sandbox_controller_core::VmId,
        promote_key: String,
        empty_digest: sandproof_protocol::lifecycle::ContentDigest,
    }

    fn create_running_vm_and_seed_promote(
        db_path: &Path,
        state: Arc<Mutex<super::mode2_test_lifecycle::fixture::State>>,
    ) -> SeededPromoteFixture {
        use super::mode2_test_lifecycle as test_lifecycle;

        let app = test_lifecycle::application(db_path, state, true);
        let context = test_lifecycle::context();
        let create = running_create_intent();
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        app.advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(test_lifecycle::fixture::template()),
            test_lifecycle::fixture::compute(),
            None,
        )
        .unwrap();
        let access = LifecycleAccessIdentity {
            protocol_version: PROTOCOL_VERSION,
            center: create.center.clone(),
            node: create.request.binding.node.clone(),
            session: create.request.binding.session.clone(),
            operation: create.request.binding.key.clone(),
            accepted_version: create.accepted_version,
            incarnation: 101.try_into().unwrap(),
        };
        let (permit, _) = app
            .lifecycle_data_authorization(
                &access,
                &context,
                sandproof_controller_service::application::DataKind::FileWrite,
            )
            .unwrap();
        let vm_id = permit.target.vm;
        drop(permit);
        let (promote_key, empty_digest) = seed_mode1_committed_promote(&app, &create, vm_id);
        SeededPromoteFixture {
            create,
            context,
            vm_id,
            promote_key,
            empty_digest,
        }
    }

    #[tokio::test]
    async fn dynamic_cleaner_survives_simulated_crash_restart_via_durable_vm_binding_and_inbox_fallback()
     {
        use super::mode2_test_lifecycle as test_lifecycle;

        let dir = tempfile::tempdir().unwrap();
        let db_path = dir.path().join("db");
        let namespace = "0123456789abcdef".to_owned();
        let chroot_base = dir.path().join("jails");
        let state = Arc::new(Mutex::new(test_lifecycle::fixture::State {
            epoch: test_lifecycle::fixture::TestEpoch::Matching,
            source: Some(SourceProcessIdentity {
                pid: 1234,
                start_time_ticks: 5678,
                boot_id: "fixture-boot".into(),
            }),
            ..test_lifecycle::fixture::State::default()
        }));
        let SeededPromoteFixture {
            create,
            context,
            vm_id,
            promote_key,
            empty_digest,
        } = create_running_vm_and_seed_promote(&db_path, Arc::clone(&state));

        let reopened_app = Arc::new(test_lifecycle::application(&db_path, state, false));
        let restarted_cleaner = Arc::new(
            DynamicMode2WinnerCleaner::for_host(
                Arc::clone(&reopened_app),
                chroot_base.clone(),
                Path::new("/usr/bin/firecracker"),
                namespace.clone(),
            )
            .unwrap(),
        );
        let runtime_id = NodeHost::checkpoint_runtime_id(&namespace, vm_id);
        let expected_socket = chroot_base
            .join("firecracker")
            .join(&runtime_id)
            .join("root")
            .join(HOT_FANOUT_VSOCK_NAME);
        std::fs::create_dir_all(expected_socket.parent().unwrap()).unwrap();

        let session = &create.request.binding.session;
        assert_eq!(
            restarted_cleaner
                .resolve_socket_path(session, &promote_key)
                .unwrap(),
            expected_socket
        );
        assert_eq!(
            restarted_cleaner
                .resolve_socket_path(session, "sandbox-1:99:1")
                .unwrap(),
            expected_socket
        );
        restarted_cleaner.observe_target_vm(session, &promote_key, vm_id.0);
        let map_key = format!("{}:{promote_key}", session.as_protocol_id().as_str());
        assert!(
            restarted_cleaner
                .observed_vms
                .lock()
                .unwrap()
                .contains_key(&map_key)
        );
        restarted_cleaner.forget_target_vm(session, &promote_key);
        assert!(
            !restarted_cleaner
                .observed_vms
                .lock()
                .unwrap()
                .contains_key(&map_key)
        );

        let server = spawn_branchd_unregister_server(&expected_socket);
        let facade = test_promote_facade(reopened_app, restarted_cleaner);
        let commit_call = HostPromoteCall {
            node: create.request.binding.node.clone(),
            session: session.clone(),
            key: create.request.binding.key.clone(),
            phase: HostPromotePhase::CommitAndSettle {
                mode1_commit_version: 2,
                diff_digest: empty_digest,
                diff_bytes: 0,
            },
        };
        let settle_reply = facade
            .drive_promote(commit_call, context, |_| {})
            .await
            .unwrap();
        assert_eq!(settle_reply.view.state, PublicPromoteState::Settled);
        assert!(!settle_reply.view.winner_pinned_mode2);
        server.join().unwrap();
    }
}
