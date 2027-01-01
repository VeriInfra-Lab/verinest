//! Queries and data routing use the SAME freshly confirmed current session row.
use crate::application::tenant_id;
use crate::{AuthorityPort, CenterApplication, HostPort, PublicTemplate, TemplateProvider};
use sandproof_api::PortError;
use sandproof_center_core::{CenterState, Sandbox, SessionPhase};
use sandproof_controller_service::application::branching::BranchAccessSelector;
use sandproof_controller_service::{
    CreateOptions,
    application::{InstanceDetail, InstanceInfo, InstancePage, ListSelection, Session},
};
use sandproof_protocol::checkpoint::{TargetId, restore::RestoreRouteIdentity};
use sandproof_protocol::internal::lifecycle::CreateBinding;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, IncarnationId, LifecycleAccessIdentity, LifecycleOperation,
    PROTOCOL_VERSION, SessionId,
};
use sandproof_protocol::numeric::bytes_to_mebibytes;
use sandproof_protocol::{SandboxId, TenantId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataRoute {
    pub identity: LifecycleAccessIdentity,
    pub branch: Option<BranchAccessSelector>,
    pub restored: Option<RestoreRouteIdentity>,
    pub authorized_at_ms: u64,
    pub max_end_at_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DataRouteResolution {
    Ready {
        route: Box<DataRoute>,
        refreshed_token: Option<String>,
    },
    NeedsGate {
        owner: TenantId,
        session: SessionId,
        phase: SessionPhase,
        auto_resume_enabled: bool,
        terminal_or_destroyed: bool,
        current_version: u64,
    },
}

fn auto_resume_enabled_for_create(create: &CreateBinding) -> Result<bool, PortError> {
    let options: CreateOptions =
        serde_json::from_slice(&create.options).map_err(|_| PortError::Busy)?;
    Ok(options.idle_policy.is_some_and(|policy| policy.auto_resume))
}
fn sandbox_lifecycle_from_options(options: &CreateOptions) -> sandproof_api::SandboxLifecycle {
    match options.idle_policy {
        Some(policy) => sandproof_api::SandboxLifecycle {
            on_timeout: match policy.on_timeout {
                sandproof_protocol::lifecycle::TimeoutAction::Pause => {
                    sandproof_api::SandboxOnTimeout::Pause
                }
                sandproof_protocol::lifecycle::TimeoutAction::Destroy => {
                    sandproof_api::SandboxOnTimeout::Kill
                }
            },
            auto_resume: policy.auto_resume,
        },
        None => sandproof_api::SandboxLifecycle {
            on_timeout: sandproof_api::SandboxOnTimeout::Kill,
            auto_resume: false,
        },
    }
}
pub(crate) fn live(record: &Sandbox, now: u64) -> bool {
    record.phase() == SessionPhase::Running
        && record
            .current_running()
            .is_some_and(|facts| now < facts.end_at_ms && now < facts.max_end_at_ms)
}
fn original_create(
    record: &Sandbox,
) -> Result<(&AcceptedLifecycleIntent, &CreateBinding), PortError> {
    let intent = record.operations().first().ok_or(PortError::Busy)?.intent();
    let LifecycleOperation::Create { create, .. } = &intent.request.operation else {
        return Err(PortError::Busy);
    };
    Ok((intent, create))
}

impl<A: AuthorityPort, H: HostPort, T: TemplateProvider> CenterApplication<A, H, T> {
    fn check_template(create: &CreateBinding, template: &PublicTemplate) -> Result<(), PortError> {
        let shape = template.resources;
        if !template.is_valid()
            || template.revision != create.template_revision
            || template.digest != create.template_digest
            || create.resources.instances != 1
            || create.resources.cpu != u64::from(shape.cpu_count)
            || create.resources.memory_bytes != shape.host_memory_bytes
            || create.resources.disk_bytes != shape.disk_bytes
        {
            return Err(PortError::Busy);
        }
        Ok(())
    }
    fn info(
        tenant: &TenantId,
        record: &Sandbox,
        template: &PublicTemplate,
    ) -> Result<InstanceInfo, PortError> {
        let (intent, create) = original_create(record)?;
        Self::check_template(create, template)?;
        let options: CreateOptions =
            serde_json::from_slice(&create.options).map_err(|_| PortError::Busy)?;
        if options.template.is_some() || options.validate().is_err() {
            return Err(PortError::Busy);
        }
        let facts = record.current_running().ok_or(PortError::Busy)?;
        Ok(InstanceInfo {
            template_id: template.template_id.clone(),
            sandbox_id: intent
                .request
                .binding
                .session
                .as_protocol_id()
                .as_str()
                .to_owned(),
            owner: tenant.as_str().parse().map_err(|_| PortError::Busy)?,
            metadata: options.metadata,
            started_at_ms: i64::try_from(facts.started_at_ms).map_err(|_| PortError::Busy)?,
            end_at_ms: i64::try_from(facts.end_at_ms).map_err(|_| PortError::Busy)?,
            envd_version: template.envd_version.clone(),
            cpu_count: u32::from(template.resources.cpu_count),
            memory_mb: template.resources.memory_mib,
            disk_size_mb: bytes_to_mebibytes(template.resources.disk_bytes)
                .ok_or(PortError::Busy)?,
        })
    }
    pub(crate) fn session_attempt(
        &self,
        tenant: &str,
        sandbox: &str,
    ) -> Result<Option<Session>, PortError> {
        Ok(self.detail_attempt(tenant, sandbox)?.map(|detail| Session {
            template_id: detail.info.template_id,
            sandbox_id: detail.info.sandbox_id,
            owner: detail.info.owner,
            envd_version: detail.info.envd_version,
            envd_access_token: detail.envd_access_token,
            domain: detail.domain,
        }))
    }
    /// # Errors
    /// Owner, immutable template, confirmed current result and time must agree.
    pub fn get(&self, tenant: &str, sandbox: &str) -> Result<InstanceDetail, PortError> {
        self.detail_attempt(tenant, sandbox)?.ok_or(PortError::Busy)
    }
    /// Owner-authorized SDK sandbox detail including real `SandboxLifecycle`
    /// (`on_timeout`, `auto_resume`). When `phase == Unloaded && auto_resume == true`,
    /// issues the initial token and returns full details so `exec`/`read`/`write`
    /// and `client.connect()` can trigger transparent auto-resume seamlessly.
    /// # Errors
    /// Foreign, terminal, or non-auto-resume unloaded sandboxes fail with `NotFound`.
    pub fn get_sandbox_detail(
        &self,
        tenant: &str,
        sandbox: &str,
    ) -> Result<sandproof_api::SandboxDetail, PortError> {
        let tenant = tenant_id(tenant)?;
        let sandbox: SandboxId = sandbox.try_into().map_err(|_| PortError::NotFound)?;
        let view = self.public_snapshot()?;
        let record = view.find(&tenant, &sandbox)?;
        let now = self.now()?;
        let (original_intent, create) = original_create(record)?;
        let options: CreateOptions =
            serde_json::from_slice(&create.options).map_err(|_| PortError::Busy)?;
        if options.template.is_some() || options.validate().is_err() {
            return Err(PortError::Busy);
        }
        let lifecycle = sandbox_lifecycle_from_options(&options);
        let auto_resume_enabled = lifecycle.auto_resume;
        if live(record, now) {
            if !view
                .state
                .node_is_reachable(&original_intent.request.binding.node, now)
            {
                return Err(PortError::Busy);
            }
            let template =
                view.bound_template(&create.template_revision, &create.template_digest)?;
            let route = route_for_record(&view.state, record, now)?;
            let restored = view.restored_routes.iter().find(|restored| {
                matches!(&restored.execution.target, TargetId::Original { .. })
                    && restored.matches_parent(&route.identity)
            });
            if restored.is_none() && view.checkpoint_fenced(&route.identity, None) {
                return Err(PortError::Busy);
            }
            let mut detail = self.detail_for_record(&view.state, &tenant, record, template)?;
            if let Some(restored) = restored {
                Self::restored_route(&view, restored, now)?;
                detail.envd_access_token = self.tokens.issue_restored(restored)?;
            }
            let mut sdk_detail: sandproof_api::SandboxDetail = detail.try_into()?;
            sdk_detail.lifecycle = lifecycle;
            return Ok(sdk_detail);
        }
        if record.phase() == SessionPhase::Unloaded && auto_resume_enabled && !record.terminating()
        {
            let template =
                view.bound_template(&create.template_revision, &create.template_digest)?;
            Self::check_template(create, template)?;
            let (started_at_ms, end_at_ms) = record
                .operations()
                .last()
                .and_then(|op| op.unloaded())
                .and_then(|obs| obs.outcome.unloaded())
                .map_or((0_u64, 0_u64), |facts| {
                    (facts.started_at_ms, facts.end_at_ms)
                });
            let info = InstanceInfo {
                template_id: template.template_id.clone(),
                sandbox_id: original_intent
                    .request
                    .binding
                    .session
                    .as_protocol_id()
                    .as_str()
                    .to_owned(),
                owner: tenant.as_str().parse().map_err(|_| PortError::Busy)?,
                metadata: options.metadata.clone(),
                started_at_ms: i64::try_from(started_at_ms).map_err(|_| PortError::Busy)?,
                end_at_ms: i64::try_from(end_at_ms).map_err(|_| PortError::Busy)?,
                envd_version: template.envd_version.clone(),
                cpu_count: u32::from(template.resources.cpu_count),
                memory_mb: template.resources.memory_mib,
                disk_size_mb: bytes_to_mebibytes(template.resources.disk_bytes)
                    .ok_or(PortError::Busy)?,
            };
            let envd_access_token = self.tokens.issue_initial(original_intent)?;
            let detail = InstanceDetail {
                info,
                envd_access_token,
                domain: self.config.domain.clone(),
                allow_internet_access: options
                    .networking
                    .as_ref()
                    .map(|networking| networking.allow_internet_access),
                network: options.networking.and_then(|networking| networking.network),
            };
            let mut sdk_detail: sandproof_api::SandboxDetail = detail.try_into()?;
            sdk_detail.info.state = "unloaded".into();
            sdk_detail.lifecycle = lifecycle;
            return Ok(sdk_detail);
        }
        Err(PortError::NotFound)
    }
    fn detail_attempt(
        &self,
        tenant: &str,
        sandbox: &str,
    ) -> Result<Option<InstanceDetail>, PortError> {
        let tenant = tenant_id(tenant)?;
        let sandbox: SandboxId = sandbox.try_into().map_err(|_| PortError::NotFound)?;
        let view = self.public_snapshot()?;
        let record = view.find(&tenant, &sandbox)?;
        if !live(record, self.now()?) {
            return Err(PortError::NotFound);
        }
        let (intent, create) = original_create(record)?;
        if !view
            .state
            .node_is_reachable(&intent.request.binding.node, self.now()?)
        {
            return Ok(None);
        }
        let template = view.bound_template(&create.template_revision, &create.template_digest)?;
        let now = self.now()?;
        let route = route_for_record(&view.state, record, now)?;
        let restored = view.restored_routes.iter().find(|restored| {
            matches!(&restored.execution.target, TargetId::Original { .. })
                && restored.matches_parent(&route.identity)
        });
        if restored.is_none() && view.checkpoint_fenced(&route.identity, None) {
            return Err(PortError::Busy);
        }
        let mut detail = self.detail_for_record(&view.state, &tenant, record, template)?;
        if let Some(restored) = restored {
            Self::restored_route(&view, restored, now)?;
            detail.envd_access_token = self.tokens.issue_restored(restored)?;
        }
        Ok(Some(detail))
    }
    pub(crate) fn detail_for_record(
        &self,
        state: &CenterState,
        tenant: &TenantId,
        record: &Sandbox,
        template: &PublicTemplate,
    ) -> Result<InstanceDetail, PortError> {
        let (original_intent, create) = original_create(record)?;
        let options: CreateOptions =
            serde_json::from_slice(&create.options).map_err(|_| PortError::Busy)?;
        let auto_resume_enabled = options.idle_policy.is_some_and(|policy| policy.auto_resume);
        let route = route_for_record(state, record, self.now()?)?;
        let envd_access_token = if auto_resume_enabled {
            self.tokens.issue_initial(original_intent)?
        } else {
            self.tokens.issue(&route.identity)?
        };
        Ok(InstanceDetail {
            info: Self::info(tenant, record, template)?,
            envd_access_token,
            domain: self.config.domain.clone(),
            allow_internet_access: options
                .networking
                .as_ref()
                .map(|networking| networking.allow_internet_access),
            network: options.networking.and_then(|networking| networking.network),
        })
    }
    /// # Errors
    /// Filter owner/visibility in one durable view before original pagination.
    pub fn list(&self, tenant: &str, selection: ListSelection) -> Result<InstancePage, PortError> {
        let tenant = tenant_id(tenant)?;
        let selection = selection.validate()?;
        let view = self.public_snapshot()?;
        let now = self.now()?;
        let items = view
            .state
            .sandboxes()
            .iter()
            .filter(|record| {
                view.visible(record)
                    && live(record, now)
                    && record.operations().first().is_some_and(|operation| {
                        operation.intent().request.binding.key.owner == tenant
                    })
            })
            .map(|record| {
                let (_, create) = original_create(record)?;
                let template =
                    view.bound_template(&create.template_revision, &create.template_digest)?;
                Self::info(&tenant, record, template)
            })
            .collect::<Result<_, _>>()?;
        selection.page(items)
    }
    /// # Errors
    /// Stable token projection never bypasses fresh full-version host authorization.
    pub fn resolve_data_route(&self, token: &str) -> Result<DataRoute, PortError> {
        let view = self.public_snapshot()?;
        let now = self.now()?;
        let mut result = None;
        for record in view.state.sandboxes() {
            if !view.visible(record) || !live(record, now) {
                continue;
            }
            let (original_intent, create) = original_create(record)?;
            let auto_resume_enabled = auto_resume_enabled_for_create(create)?;
            let route = route_for_record(&view.state, record, now)?;
            let token_matches = if auto_resume_enabled {
                self.tokens.verify_initial(original_intent, token)
            } else {
                self.tokens.verify(&route.identity, token)
            };
            if token_matches {
                if view.restored_routes.iter().any(|replacement| {
                    matches!(&replacement.execution.target, TargetId::Original { .. })
                        && replacement.matches_parent(&route.identity)
                }) {
                    return Err(PortError::NotFound);
                }
                if view.checkpoint_fenced(&route.identity, None) {
                    return Err(PortError::Busy);
                }
                if result.is_some() {
                    return Err(PortError::Busy);
                }
                if !view.state.node_is_reachable(&route.identity.node, now) {
                    sandproof_controller_service::application::fault::FaultRecord::application(
                        sandproof_controller_service::application::fault::FaultStage::CenterNodeFreshness,
                        &PortError::Busy,
                        sandproof_controller_service::application::fault::FaultContext::default(),
                    ).emit();
                    return Err(PortError::Busy);
                }
                result = Some(route);
            }
        }
        for selector in &view.branch_routes {
            if !self.tokens.verify_branch(selector, token) {
                continue;
            }
            if view
                .restored_routes
                .iter()
                .any(|route| replaces_branch(route, selector))
            {
                return Err(PortError::NotFound);
            }
            if result.is_some() {
                return Err(PortError::Busy);
            }
            let mut route = Self::branch_route(&view, selector, now)?;
            route.branch = Some(selector.clone());
            result = Some(route);
        }
        for restored in &view.restored_routes {
            if self.tokens.verify_restored(restored, token) {
                if result.is_some() {
                    return Err(PortError::Busy);
                }
                result = Some(Self::restored_route(&view, restored, now)?);
            }
        }
        result.ok_or(PortError::NotFound)
    }

    /// Authenticate a data-plane token against live or wake-eligible visible
    /// sandboxes without allocating singleflight state for unauthenticated callers.
    ///
    /// # Errors
    /// Unauthenticated, replaced, or hidden tokens fail with `NotFound`.
    /// Fenced or unreachable live nodes fail with `Busy`.
    pub fn resolve_data_route_or_wake_target(
        &self,
        token: &str,
    ) -> Result<DataRouteResolution, PortError> {
        let view = self.public_snapshot()?;
        let now = self.now()?;
        let mut resolution: Option<DataRouteResolution> = None;

        for record in view.state.sandboxes() {
            if !view.visible(record) {
                continue;
            }
            let (original_intent, create) = original_create(record)?;
            let auto_resume_enabled = auto_resume_enabled_for_create(create)?;
            let identity = identity_for_record(record)?;
            let token_matches = if auto_resume_enabled {
                self.tokens.verify_initial(original_intent, token)
            } else {
                self.tokens.verify(&identity, token)
            };
            if !token_matches {
                continue;
            }

            if view.restored_routes.iter().any(|replacement| {
                matches!(&replacement.execution.target, TargetId::Original { .. })
                    && replacement.matches_parent(&identity)
            }) {
                return Err(PortError::NotFound);
            }
            if view.checkpoint_fenced(&identity, None) {
                return Err(PortError::Busy);
            }
            if resolution.is_some() {
                return Err(PortError::Busy);
            }

            let phase = record.phase();
            if phase == SessionPhase::Running && live(record, now) {
                if !view.state.node_is_reachable(&identity.node, now) {
                    sandproof_controller_service::application::fault::FaultRecord::application(
                        sandproof_controller_service::application::fault::FaultStage::CenterNodeFreshness,
                        &PortError::Busy,
                        sandproof_controller_service::application::fault::FaultContext::default(),
                    )
                    .emit();
                    return Err(PortError::Busy);
                }
                let route = route_for_record(&view.state, record, now)?;
                let refreshed_token = if auto_resume_enabled {
                    self.tokens.issue_initial(original_intent).ok()
                } else {
                    None
                };
                resolution = Some(DataRouteResolution::Ready {
                    route: Box::new(route),
                    refreshed_token,
                });
            } else {
                let terminal_or_destroyed = matches!(
                    phase,
                    SessionPhase::StateLost | SessionPhase::Terminating | SessionPhase::Cleaned
                ) || max_end_reached(record, now);
                resolution = Some(DataRouteResolution::NeedsGate {
                    owner: identity.operation.owner,
                    session: identity.session,
                    phase,
                    auto_resume_enabled,
                    terminal_or_destroyed,
                    current_version: identity.accepted_version,
                });
            }
        }
        for selector in &view.branch_routes {
            if !self.tokens.verify_branch(selector, token) {
                continue;
            }
            if view
                .restored_routes
                .iter()
                .any(|route| replaces_branch(route, selector))
            {
                return Err(PortError::NotFound);
            }
            if resolution.is_some() {
                return Err(PortError::Busy);
            }
            let mut route = Self::branch_route(&view, selector, now)?;
            route.branch = Some(selector.clone());
            resolution = Some(DataRouteResolution::Ready {
                route: Box::new(route),
                refreshed_token: None,
            });
        }
        for restored in &view.restored_routes {
            if self.tokens.verify_restored(restored, token) {
                if resolution.is_some() {
                    return Err(PortError::Busy);
                }
                let route = Self::restored_route(&view, restored, now)?;
                resolution = Some(DataRouteResolution::Ready {
                    route: Box::new(route),
                    refreshed_token: None,
                });
            }
        }

        resolution.ok_or(PortError::NotFound)
    }

    pub(crate) fn branch_session_attempt(
        &self,
        tenant: &TenantId,
        sandbox: &SandboxId,
    ) -> Result<Option<Session>, PortError> {
        let view = self.public_snapshot()?;
        let Some(selector) = view
            .branch_routes
            .iter()
            .find(|selector| &selector.branch == sandbox)
        else {
            return Ok(None);
        };
        if &selector.operation.owner != tenant {
            return Err(PortError::NotFound);
        }
        let now = self.now()?;
        let restored = view
            .restored_routes
            .iter()
            .find(|route| replaces_branch(route, selector));
        let token = if let Some(restored) = restored {
            Self::restored_route(&view, restored, now)?;
            self.tokens.issue_restored(restored)?
        } else {
            Self::branch_route(&view, selector, now)?;
            self.tokens.issue_branch(selector)?
        };
        let parent = view
            .state
            .lifecycle_session(tenant, &selector.batch.parent)
            .ok_or(PortError::NotFound)?;
        let (_, create) = original_create(parent)?;
        let template = view.bound_template(&create.template_revision, &create.template_digest)?;
        Ok(Some(Session {
            template_id: template.template_id.clone(),
            sandbox_id: sandbox.as_str().to_owned(),
            owner: tenant.as_str().parse().map_err(|_| PortError::Busy)?,
            envd_version: template.envd_version.clone(),
            envd_access_token: token,
            domain: self.config.domain.clone(),
        }))
    }

    fn branch_route(
        view: &crate::PublicSnapshot,
        selector: &BranchAccessSelector,
        now: u64,
    ) -> Result<DataRoute, PortError> {
        // The selector comes from the confirmed branch ledger. A platform
        // carrier can be hidden from all root routes and still host it.
        let parent = view
            .state
            .lifecycle_session(&selector.operation.owner, &selector.batch.parent)
            .ok_or(PortError::NotFound)?;
        let route = route_for_record(&view.state, parent, now)?;
        if view.checkpoint_fenced(&route.identity, Some(&selector.branch)) {
            return Err(PortError::Busy);
        }
        if !selector.matches_parent(&route.identity) {
            return Err(PortError::NotFound);
        }
        if !view.state.node_is_reachable(&route.identity.node, now) {
            return Err(PortError::Busy);
        }
        Ok(route)
    }

    fn restored_route(
        view: &crate::PublicSnapshot,
        restored: &RestoreRouteIdentity,
        now: u64,
    ) -> Result<DataRoute, PortError> {
        let execution = &restored.execution;
        let owner = &restored.operation.owner;
        let carrier = view
            .state
            .lifecycle_session(owner, &execution.session)
            .ok_or(PortError::NotFound)?;
        let mut route = route_for_record(&view.state, carrier, now)?;
        let accessible = match &execution.target {
            TargetId::Original { .. } => view.visible(carrier),
            TargetId::Branch { branch } => view.branch_routes.iter().any(|selector| {
                &selector.branch == branch && selector.matches_parent(&route.identity)
            }),
        };
        if !accessible || !restored.matches_parent(&route.identity) {
            return Err(PortError::NotFound);
        }
        if view.restored_fenced(restored)
            || !view.state.node_is_reachable(&route.identity.node, now)
        {
            return Err(PortError::Busy);
        }
        route.restored = Some(restored.clone());
        Ok(route)
    }
}

fn replaces_branch(route: &RestoreRouteIdentity, selector: &BranchAccessSelector) -> bool {
    route.operation.owner == selector.operation.owner
        && route.operation.deployment == selector.operation.deployment
        && route.execution.session == selector.batch.parent
        && route.execution.incarnation == selector.batch.incarnation
        && matches!(&route.execution.target, TargetId::Branch { branch } if *branch == selector.branch)
}

fn max_end_reached(record: &Sandbox, now: u64) -> bool {
    if let Some(facts) = record.last_running() {
        return now >= facts.max_end_at_ms || now >= facts.end_at_ms;
    }
    if let Some(unloaded) = record
        .operations()
        .last()
        .and_then(|op| op.unloaded())
        .and_then(|obs| obs.outcome.unloaded())
    {
        return now >= unloaded.max_end_at_ms || now >= unloaded.end_at_ms;
    }
    record.termination_due(now)
}

fn identity_for_record(record: &Sandbox) -> Result<LifecycleAccessIdentity, PortError> {
    let current = record.operations().last().ok_or(PortError::Busy)?.intent();
    let fallback_incarnation = IncarnationId::try_from(1).map_err(|_| PortError::Busy)?;
    let incarnation = match &current.request.operation {
        LifecycleOperation::Create {
            target_incarnation, ..
        }
        | LifecycleOperation::Resume {
            target_incarnation, ..
        } => *target_incarnation,
        LifecycleOperation::Renew { incarnation, .. } => *incarnation,
        LifecycleOperation::Unload {
            source_incarnation, ..
        } => *source_incarnation,
        LifecycleOperation::Destroy {} => record
            .operations()
            .iter()
            .rev()
            .find_map(|op| match &op.intent().request.operation {
                LifecycleOperation::Create {
                    target_incarnation, ..
                }
                | LifecycleOperation::Resume {
                    target_incarnation, ..
                } => Some(*target_incarnation),
                LifecycleOperation::Renew { incarnation, .. } => Some(*incarnation),
                LifecycleOperation::Unload {
                    source_incarnation, ..
                } => Some(*source_incarnation),
                LifecycleOperation::Destroy {} => None,
            })
            .unwrap_or(fallback_incarnation),
    };
    Ok(LifecycleAccessIdentity {
        protocol_version: PROTOCOL_VERSION,
        center: current.center.clone(),
        node: current.request.binding.node.clone(),
        session: current.request.binding.session.clone(),
        operation: current.request.binding.key.clone(),
        accepted_version: current.accepted_version,
        incarnation,
    })
}

pub(crate) fn route_for_record(
    state: &CenterState,
    record: &Sandbox,
    now: u64,
) -> Result<DataRoute, PortError> {
    if !live(record, now) {
        return Err(PortError::NotFound);
    }
    let (original, _) = original_create(record)?;
    let original_binding = &original.request.binding;
    let same = state
        .lifecycle_session(&original_binding.key.owner, &original_binding.session)
        .ok_or(PortError::NotFound)?;
    if same != record {
        return Err(PortError::Busy);
    }
    let current = record.operations().last().ok_or(PortError::Busy)?.intent();
    let incarnation = match &current.request.operation {
        LifecycleOperation::Create {
            target_incarnation, ..
        }
        | LifecycleOperation::Resume {
            target_incarnation, ..
        } => *target_incarnation,
        LifecycleOperation::Renew { incarnation, .. } => *incarnation,
        LifecycleOperation::Unload {
            source_incarnation, ..
        } if record
            .operations()
            .last()
            .and_then(|operation| operation.unloaded())
            .and_then(|observation| observation.outcome.continued())
            .is_some() =>
        {
            *source_incarnation
        }
        _ => return Err(PortError::NotFound),
    };
    Ok(DataRoute {
        branch: None,
        restored: None,
        identity: LifecycleAccessIdentity {
            protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
            center: current.center.clone(),
            node: current.request.binding.node.clone(),
            session: current.request.binding.session.clone(),
            operation: current.request.binding.key.clone(),
            accepted_version: current.accepted_version,
            incarnation,
        },
        authorized_at_ms: now,
        max_end_at_ms: record
            .current_running()
            .ok_or(PortError::Busy)?
            .max_end_at_ms,
    })
}
