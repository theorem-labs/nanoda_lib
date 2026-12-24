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
