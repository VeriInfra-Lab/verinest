#![allow(
    dead_code,
    reason = "shared component fixture; each suite selects its own helpers"
)]
use sandproof_protocol::internal::NodeIdentity;
use sandproof_protocol::internal::lifecycle::{CreateBinding, Resources};

pub fn resources(instances: u64) -> Resources {
    Resources {
        instances,
        cpu: instances,
        memory_bytes: instances * 1024,
        disk_bytes: instances * 4096,
    }
}

pub fn node(name: &str) -> NodeIdentity {
    NodeIdentity {
        deployment_id: "fixture-deployment".try_into().unwrap(),
        node_id: name.try_into().unwrap(),
        node_generation: 1.try_into().unwrap(),
    }
}

pub fn binding() -> CreateBinding {
    CreateBinding {
        template_revision: "template-revision".try_into().unwrap(),
        template_digest: [1; 32],
        resources: resources(1),
        options: br#"{"env_vars":{},"metadata":{}}"#.to_vec(),
        startup_deadline_ms: 1000,
        timeout_ms: 100,
        max_lifetime_ms: 500,
    }
}
