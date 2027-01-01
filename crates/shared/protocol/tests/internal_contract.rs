use sandproof_protocol::{
    DeploymentId, NodeId,
    internal::{
        INTERNAL_PROTOCOL_VERSION, InternalError, NodeIdentity, PositiveCounter,
        lifecycle::{CreateBinding, Resources},
    },
};

#[path = "support/lifecycle.rs"]
mod lifecycle;

#[test]
fn deployed_contract_formats_bind_the_single_retention_lane_protocol() {
    let versions = sandproof_protocol::internal::ContractVersions::current();
    assert_eq!(versions.internal_protocol, INTERNAL_PROTOCOL_VERSION);
    assert_eq!(versions.internal_protocol, 2);
    assert_eq!(versions.center_store, 11);
    assert_eq!(versions.host_store, 24);
}

#[test]
fn create_binding_and_resources_enforce_positive_bounded_shapes() {
    let valid = lifecycle::binding();
    assert!(valid.is_valid());
    let mut multi_instance = valid.clone();
    multi_instance.resources.instances = 2;
    assert!(!multi_instance.is_valid());
    let mut empty_options = valid.clone();
    empty_options.options.clear();
    assert!(!empty_options.is_valid());
    let mut overflow_deadline = valid;
    overflow_deadline.startup_deadline_ms = u64::MAX;
    assert!(!overflow_deadline.is_valid());
    assert!(!Resources::ZERO.positive());
    assert!(Resources::ZERO.fits(lifecycle::resources(1)));
    let max_resources = Resources {
        instances: u64::MAX,
        cpu: 1,
        memory_bytes: 1,
        disk_bytes: 1,
    };
    assert!(max_resources.checked_add(lifecycle::resources(1)).is_none());
    let encoded = serde_json::to_vec(&lifecycle::binding()).unwrap();
    assert_eq!(
        serde_json::from_slice::<CreateBinding>(&encoded).unwrap(),
        lifecycle::binding()
    );
}

fn node() -> NodeIdentity {
    NodeIdentity {
        deployment_id: DeploymentId::try_from("deployment-a").unwrap(),
        node_id: NodeId::try_from("node-a").unwrap(),
        node_generation: PositiveCounter::try_from(1).unwrap(),
    }
}

#[test]
fn malformed_ids_fields_counters_and_counter_exhaustion_fail_closed() {
    assert!(DeploymentId::try_from("../private").is_err());
    assert!(NodeId::try_from("").is_err());
    assert!(PositiveCounter::try_from(0).is_err());
    let maximum = PositiveCounter::try_from(u64::MAX).unwrap();
    assert_eq!(maximum.checked_next(), Err(InternalError::InvalidCounter));
    assert!(serde_json::from_str::<PositiveCounter>("0").is_err());
    let mut encoded = serde_json::to_value(node()).unwrap();
    encoded["untrusted_url"] = "https://elsewhere.invalid".into();
    assert!(serde_json::from_value::<NodeIdentity>(encoded).is_err());
    let mut encoded = serde_json::to_value(node()).unwrap();
    encoded["node_generation"] = 0.into();
    assert!(serde_json::from_value::<NodeIdentity>(encoded).is_err());
}

#[test]
fn private_counter_representation_keeps_wire_and_all_numeric_boundaries() {
    for value in [1, 2, u64::MAX - 1, u64::MAX] {
        let counter = PositiveCounter::try_from(value).unwrap();
        assert_eq!(counter.get(), value);
        let encoded = serde_json::to_string(&counter).unwrap();
        assert_eq!(encoded, value.to_string());
        assert_eq!(
            serde_json::from_str::<PositiveCounter>(&encoded).unwrap(),
            counter
        );
        let expected = value
            .checked_add(1)
            .ok_or(InternalError::InvalidCounter)
            .and_then(PositiveCounter::try_from);
        assert_eq!(counter.checked_next(), expected);
        assert_eq!(counter.get(), value);
    }
    for malformed in ["0", "-1", "18446744073709551616", "1.0", "null", "\"1\""] {
        assert!(serde_json::from_str::<PositiveCounter>(malformed).is_err());
    }
}
