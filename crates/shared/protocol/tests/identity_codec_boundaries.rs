//! Codec shape checks remain distinct from protocol/foreign-node validation.
use sandproof_protocol::internal::{NodeIdentity, PositiveCounter};
use serde_json::{Value, json};

fn node_identity() -> NodeIdentity {
    NodeIdentity {
        deployment_id: "deployment-a".try_into().unwrap(),
        node_id: "node-a".try_into().unwrap(),
        node_generation: PositiveCounter::try_from(1).unwrap(),
    }
}

#[test]
fn round_trip_keeps_every_field_and_full_width_without_float_conversion() {
    for number in [1, (1 << 53) + 1, u64::MAX] {
        let value = NodeIdentity {
            deployment_id: "D".repeat(128).try_into().unwrap(),
            node_id: "N".repeat(128).try_into().unwrap(),
            node_generation: number.try_into().unwrap(),
        };
        let encoded = serde_json::to_vec(&value).unwrap();
        assert_eq!(
            serde_json::from_slice::<NodeIdentity>(&encoded).unwrap(),
            value
        );
        assert!(encoded.len() <= sandproof_protocol::internal::DATA_IDENTITY_BYTES);
    }
}

#[test]
fn every_required_or_unknown_field_and_duplicate_object_key_fail_closed() {
    let value = serde_json::to_value(node_identity()).unwrap();
    let keys: Vec<_> = value.as_object().unwrap().keys().cloned().collect();
    assert_eq!(keys.len(), 3);
    for key in keys {
        let mut missing = value.clone();
        missing.as_object_mut().unwrap().remove(&key);
        assert!(
            serde_json::from_value::<NodeIdentity>(missing).is_err(),
            "{key}"
        );
        let mut unknown = value.clone();
        unknown["extra"] = json!(true);
        assert!(serde_json::from_value::<NodeIdentity>(unknown).is_err());
        let duplicate = format!(
            "{{{}:{},{}",
            serde_json::to_string(&key).unwrap(),
            serde_json::to_string(&value[&key]).unwrap(),
            &serde_json::to_string(&value).unwrap()[1..]
        );
        assert!(
            serde_json::from_str::<NodeIdentity>(&duplicate).is_err(),
            "{key}"
        );
    }
}

#[test]
fn restoration_uses_original_identifier_and_numeric_constructor_domains() {
    let original = serde_json::to_value(node_identity()).unwrap();
    for invalid in [
        json!(""),
        json!("a b"),
        json!("é"),
        json!("../x"),
        json!("x".repeat(129)),
        Value::Null,
    ] {
        for field in ["deployment_id", "node_id"] {
            let mut value = original.clone();
            value[field] = invalid.clone();
            assert!(
                serde_json::from_value::<NodeIdentity>(value).is_err(),
                "{field}"
            );
        }
    }
    for invalid in [json!(0), json!(-1), json!(1.0), json!("1"), Value::Null] {
        let mut value = original.clone();
        value["node_generation"] = invalid;
        assert!(serde_json::from_value::<NodeIdentity>(value).is_err());
    }
    let encoded = serde_json::to_string(&original).unwrap();
    let malformed = encoded.replace(
        "\"node_generation\":1",
        "\"node_generation\":18446744073709551616",
    );
    assert_ne!(malformed, encoded);
    assert!(serde_json::from_str::<NodeIdentity>(&malformed).is_err());
}

#[test]
fn json_escape_spellings_decode_to_the_same_node_identity() {
    let expected = node_identity();
    let alternate = serde_json::to_string(&expected)
        .unwrap()
        .replace("node-a", "node-\\u0061");
    assert_eq!(
        serde_json::from_str::<NodeIdentity>(&alternate).unwrap(),
        expected
    );
}
