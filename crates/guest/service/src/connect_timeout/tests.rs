use super::*;
use axum::http::HeaderValue;

#[test]
fn execution_and_response_contexts_keep_their_distinct_zero_and_negative_rules() {
    let now = Instant::now();
    let original = now + Duration::from_secs(30);
    for (value, execution, response) in [
        ("", None, original),
        ("0", None, now),
        ("+0", None, now),
        ("-0", None, now),
        ("-1", None, now),
        ("-999999999", None, now),
        (
            "+1",
            Some(Duration::from_millis(1)),
            now + Duration::from_millis(1),
        ),
        (
            "9999999999",
            Some(Duration::from_millis(9_999_999_999)),
            original,
        ),
    ] {
        let mut headers = HeaderMap::new();
        headers.append("connect-timeout-ms", value.parse().unwrap());
        // Go Header.Get ignores subsequent fields even when they are invalid.
        headers.append("connect-timeout-ms", "invalid".parse().unwrap());
        assert_eq!(execution_duration(&headers), Ok(execution), "{value:?}");
        assert_eq!(deadline(&headers, now, original), Ok(response), "{value:?}");
    }
    assert_eq!(execution_duration(&HeaderMap::new()), Ok(None));
    assert_eq!(deadline(&HeaderMap::new(), now, original), Ok(original));
}

#[test]
fn both_contexts_reject_malformed_or_oversized_first_values() {
    let now = Instant::now();
    for value in [
        b"+".as_slice(),
        b"-",
        b" 1",
        b"1 ",
        b"1.0",
        b"1e3",
        b"10000000000",
        b"+9999999999",
        b"-9999999999",
        b"\xff",
    ] {
        let mut headers = HeaderMap::new();
        headers.append(
            "connect-timeout-ms",
            HeaderValue::from_bytes(value).unwrap(),
        );
        headers.append("connect-timeout-ms", "1".parse().unwrap());
        let reason = if value.len() > 10 {
            TimeoutReason::TooLong
        } else {
            TimeoutReason::Invalid
        };
        assert_eq!(execution_duration(&headers), Err(reason));
        let error = deadline(&headers, now, now + Duration::from_secs(1)).unwrap_err();
        assert_eq!(error.reason(), reason);
        assert_eq!(error.value(), value);
    }
}

#[test]
fn stream_deadline_unclamps_long_and_absent_timeouts_while_preserving_short_and_expired() {
    let now = Instant::now();
    let ordinary = Duration::from_secs(30);
    let preflight_clamped = now + ordinary;

    // Absent header -> MAX_STREAM_TIMEOUT (e.g. SDK timeout=0).
    assert_eq!(
        stream_deadline(&HeaderMap::new(), now, preflight_clamped, ordinary),
        Ok(now + MAX_STREAM_TIMEOUT)
    );

    // Positive header longer than ordinary.timeout -> unclamped (bounded by MAX_STREAM_TIMEOUT).
    let mut long_headers = HeaderMap::new();
    long_headers.insert("connect-timeout-ms", "60000".parse().unwrap());
    assert_eq!(
        stream_deadline(&long_headers, now, preflight_clamped, ordinary),
        Ok(now + Duration::from_mins(1))
    );

    // Huge header -> capped at MAX_STREAM_TIMEOUT.
    let mut huge_headers = HeaderMap::new();
    huge_headers.insert("connect-timeout-ms", "9999999999".parse().unwrap());
    assert_eq!(
        stream_deadline(&huge_headers, now, preflight_clamped, ordinary),
        Ok(now + MAX_STREAM_TIMEOUT)
    );

    // Positive header shorter than ordinary.timeout -> preserves exact preflight deadline.
    let short_preflight = now + Duration::from_secs(5);
    let mut short_headers = HeaderMap::new();
    short_headers.insert("connect-timeout-ms", "5000".parse().unwrap());
    assert_eq!(
        stream_deadline(
            &short_headers,
            now + Duration::from_millis(200),
            short_preflight,
            ordinary
        ),
        Ok(short_preflight)
    );

    // Zero/negative headers remain expired and never extend.
    for value in ["0", "-1"] {
        let mut headers = HeaderMap::new();
        headers.insert("connect-timeout-ms", value.parse().unwrap());
        assert_eq!(
            stream_deadline(&headers, now, preflight_clamped, ordinary),
            Ok(now)
        );
    }
}
