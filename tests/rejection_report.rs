use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Output, Stdio};

const EXPORT: &str = include_str!("../test_resources/RejectionReport/export");

fn check(config: &str, export: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_nanoda_bin"))
        .args([config, "--report-rejections"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(export.as_bytes()).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn lists_both_rejections_but_not_the_accepted_declaration() {
    for config in ["test_resources/RejectionReport/serial.json", "test_resources/RejectionReport/parallel.json"] {
        let output = check(config, EXPORT);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(serde_json::from_slice::<Value>(&output.stdout).unwrap(), json!({"failed": ["first", "second"]}));
        let valid = EXPORT.lines().filter(|line| !line.contains("\"value\":1")).collect::<Vec<_>>().join("\n");
        let output = check(config, &valid);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(serde_json::from_slice::<Value>(&output.stdout).unwrap(), json!({"failed": []}));
    }
}

#[test]
fn invalid_export_has_no_declaration_report() {
    let output = check("test_resources/RejectionReport/serial.json", "not an export\n");
    assert!(!output.status.success());
    assert!(output.stdout.is_empty(), "{output:?}");
}

#[test]
fn report_requires_one_supported_header_first() {
    let (header, declarations) = EXPORT.split_once('\n').unwrap();
    for (kind, input) in [
        ("empty", String::new()),
        ("missing", declarations.to_owned()),
        ("late", format!("{declarations}{header}\n")),
        ("duplicate", format!("{EXPORT}{header}\n")),
        ("duplicate meta key", include_str!("../test_resources/RejectionReport/duplicate-key.ndjson").to_owned()),
        ("indexed header", include_str!("../test_resources/RejectionReport/index-on-header.ndjson").to_owned()),
        ("unsupported version", include_str!("../test_resources/RejectionReport/bad-version.ndjson").to_owned()),
        ("partial", include_str!("../test_resources/RejectionReport/format-only.ndjson").to_owned()),
    ] {
        let output = check("test_resources/RejectionReport/serial.json", &input);
        assert_eq!(output.status.code(), Some(2), "{kind}: {output:?}");
        assert!(output.stdout.is_empty(), "{kind}: {output:?}");
    }
}

#[test]
fn only_single_body_records_and_nonempty_exports_can_report() {
    let config = "test_resources/RejectionReport/serial.json";
    for input in [
        include_str!("../test_resources/RejectionReport/mixed-body.ndjson"),
        include_str!("../test_resources/RejectionReport/nanoda-extra-header-only.ndjson"),
        include_str!("../test_resources/RejectionReport/unknown-field-on-declaration-record.ndjson"),
    ] {
        let output = check(config, input);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
    }
}

#[test]
fn undeclared_constant_universe_is_a_named_rejection() {
    for (input, want) in [
        (include_str!("../test_resources/RejectionReport/unbound-universe.ndjson"), json!({"failed": ["first", "second"]})),
        (include_str!("../test_resources/RejectionReport/bound-universe-control.ndjson"), json!({"failed": ["second"]})),
    ] {
        let output = check("test_resources/RejectionReport/serial.json", input);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(serde_json::from_slice::<Value>(&output.stdout).unwrap(), want);
    }
}

#[test]
fn wrong_universe_arity_and_projection_are_named_rejections() {
    for input in [
        include_str!("../test_resources/RejectionReport/wrong-arity.ndjson"),
        include_str!("../test_resources/RejectionReport/wrong-projection.ndjson"),
    ] {
        let output = check("test_resources/RejectionReport/serial.json", input);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(serde_json::from_slice::<Value>(&output.stdout).unwrap(), json!({"failed": ["first", "second"]}));
    }
}
