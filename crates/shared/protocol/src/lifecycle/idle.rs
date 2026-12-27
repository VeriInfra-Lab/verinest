//! Optional idle timeout policy carried on create requests.
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TimeoutAction {
    #[default]
    Pause,
    Destroy,
}

const fn default_auto_resume() -> bool {
    true
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IdlePolicy {
    pub idle_timeout_ms: u64,
    #[serde(default)]
    pub on_timeout: TimeoutAction,
    #[serde(default = "default_auto_resume")]
    pub auto_resume: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn idle_policy_defaults_to_pause_and_auto_resume_true() {
        let parsed: IdlePolicy = serde_json::from_str(r#"{"idle_timeout_ms":60000}"#).unwrap();
        assert_eq!(
            parsed,
            IdlePolicy {
                idle_timeout_ms: 60_000,
                on_timeout: TimeoutAction::Pause,
                auto_resume: true,
            }
        );
    }

    #[test]
    fn idle_policy_roundtrips_explicit_fields_and_rejects_unknown() {
        let policy = IdlePolicy {
            idle_timeout_ms: 15_000,
            on_timeout: TimeoutAction::Destroy,
            auto_resume: false,
        };
        let json = serde_json::to_string(&policy).unwrap();
        assert_eq!(serde_json::from_str::<IdlePolicy>(&json).unwrap(), policy);
        assert!(
            serde_json::from_str::<IdlePolicy>(r#"{"idle_timeout_ms":1000,"extra":true}"#).is_err()
        );
    }
}
