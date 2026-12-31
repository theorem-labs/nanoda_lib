use serde_json::{json, Value};
use std::collections::HashMap;
use std::io::Write;
use std::process::{Command, Output, Stdio};

const EXPORT: &str = include_str!("../test_resources/RejectionReport/export");

fn check(config: &str, export: &str) -> Output {
    check_with_targets(config, export, "test_resources/RejectionReport/no-targets.json")
}

fn check_with_targets(config: &str, export: &str, targets: &str) -> Output {
    report(config, export, targets, &[])
}

fn report(config: &str, export: &str, targets: &str, extra: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_nanoda_bin"))
        .args([config, "--report-rejections", targets])
        .args(extra)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(export.as_bytes()).unwrap();
    child.wait_with_output().unwrap()
}

fn rejected(output: &Output) -> Vec<String> {
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    report["rejections"].as_object().unwrap().keys().cloned().collect()
}

#[test]
fn lists_both_rejections_but_not_the_accepted_declaration() {
    for config in ["test_resources/RejectionReport/serial.json", "test_resources/RejectionReport/parallel.json"] {
        let output = check(config, EXPORT);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(rejected(&output), ["first", "second"]);
        let valid = EXPORT.lines().filter(|line| !line.contains("\"value\":1")).collect::<Vec<_>>().join("\n");
        let output = check(config, &valid);
        assert!(output.status.success(), "{output:?}");
        assert!(rejected(&output).is_empty());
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
        (include_str!("../test_resources/RejectionReport/unbound-universe.ndjson"), vec!["first", "second"]),
        (include_str!("../test_resources/RejectionReport/bound-universe-control.ndjson"), vec!["second"]),
    ] {
        let output = check("test_resources/RejectionReport/serial.json", input);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(rejected(&output), want);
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
        assert_eq!(rejected(&output), ["first", "second"]);
    }
}

#[test]
fn advertises_target_report_protocol_two() {
    let output = Command::new(env!("CARGO_BIN_EXE_nanoda_bin"))
        .arg("--report-rejections-version")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(output.stdout, b"2\n");
}

#[test]
fn reports_exact_targets_and_the_root_that_blocked_each_skip() {
    let export = format!("{EXPORT}{}", concat!(
        "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"dependent\"}}\n",
        "{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}\n",
        "{\"thm\":{\"name\":6,\"type\":1,\"value\":3,\"levelParams\":[],\"all\":[6]}}\n",
    ));
    let request = "test_resources/RejectionReport/targets.json";
    for config in ["test_resources/RejectionReport/serial.json", "test_resources/RejectionReport/parallel.json"] {
        let output = check_with_targets(config, &export, request);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["targets"], json!([
            {"name": "first", "verdict": "rejected", "root": "first"},
            {"name": "dependent", "verdict": "skipped", "root": "first"},
            {"name": "healthy", "verdict": "accepted"}
        ]));
        assert!(!report["rejections"]["first"].as_str().unwrap().is_empty());
        let missing = check_with_targets(config, EXPORT, request);
        assert_eq!(missing.status.code(), Some(2), "{missing:?}");
        assert!(missing.stdout.is_empty());
    }
}

#[test]
fn a_dotted_name_does_not_match_a_single_quoted_component() {
    let export = EXPORT.replace("\"str\":\"healthy\"", "\"str\":\"Alias.healthy\"");
    let config = "test_resources/RejectionReport/serial.json";
    let wrong = check_with_targets(config, &export, "test_resources/RejectionReport/dotted-target.json");
    assert_eq!(wrong.status.code(), Some(2), "{wrong:?}");
    assert!(wrong.stdout.is_empty());
    let matching = check_with_targets(config, &export, "test_resources/RejectionReport/quoted-target.json");
    assert_eq!(matching.status.code(), Some(1), "{matching:?}");
    let report: Value = serde_json::from_slice(&matching.stdout).unwrap();
    assert_eq!(report["targets"], json!([{"name": "«Alias.healthy»", "verdict": "accepted"}]));
}

#[test]
fn a_numeric_component_is_spelled_bare_and_a_quoted_one_is_a_string() {
    // `healthy` becomes `first.17` twice: once with the number 17 as its last component (a num name record), and once
    // with the string "17" (a str name record). Each spelling names one of them and is missing from the other export.
    let healthy = "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"healthy\"}}";
    assert_eq!(EXPORT.matches(healthy).count(), 1);
    let config = "test_resources/RejectionReport/serial.json";
    let bare = "test_resources/RejectionReport/numeric-target.json";
    let quoted = "test_resources/RejectionReport/quoted-numeric-target.json";
    for (record, found, missing, printed) in [
        ("{\"in\":4,\"num\":{\"i\":17,\"pre\":3}}", bare, quoted, "first.17"),
        ("{\"in\":4,\"str\":{\"pre\":3,\"str\":\"17\"}}", quoted, bare, "first.«17»"),
    ] {
        let export = EXPORT.replace(healthy, record);
        let output = check_with_targets(config, &export, found);
        assert_eq!(output.status.code(), Some(1), "{record}: {output:?}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["targets"], json!([{"name": printed, "verdict": "accepted"}]), "{record}");
        let output = check_with_targets(config, &export, missing);
        assert_eq!(output.status.code(), Some(2), "{record}: {output:?}");
        assert!(output.stdout.is_empty(), "{record}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("is missing from the export"), "{record}: {stderr}");
    }
}

#[test]
fn help_describes_report_protocol_two() {
    for flag in ["-h", "--help"] {
        let output = Command::new(env!("CARGO_BIN_EXE_nanoda_bin")).arg(flag).output().unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let help = String::from_utf8(output.stdout).unwrap();
        assert!(help.contains("### Reporting mode (report protocol 2)"), "{help}");
        assert!(help.contains("`nanoda_bin --report-rejections-version` prints `2`"), "{help}");
        assert!(help.contains("`targets`: one entry for each requested name"), "{help}");
    }
}

#[test]
fn fail_fast_gives_no_report_on_the_first_rejection() {
    let request = "test_resources/RejectionReport/healthy-target.json";
    let valid = EXPORT.lines().filter(|line| !line.contains("\"value\":1")).collect::<Vec<_>>().join("\n");
    for config in ["test_resources/RejectionReport/serial.json", "test_resources/RejectionReport/parallel.json"] {
        // Without it, the rejections are reported and the requested target is accepted.
        let full = report(config, EXPORT, request, &[]);
        assert_eq!(full.status.code(), Some(1), "{full:?}");
        let report_value: Value = serde_json::from_slice(&full.stdout).unwrap();
        assert_eq!(report_value["targets"], json!([{"name": "healthy", "verdict": "accepted"}]));
        // With it, the first rejection stops the check, also when every requested target would be accepted.
        let fast = report(config, EXPORT, request, &["--fail-fast"]);
        assert_eq!(fast.status.code(), Some(2), "{fast:?}");
        assert!(fast.stdout.is_empty(), "{fast:?}");
        // An export with no rejection gives its complete report with or without it.
        let clean = report(config, &valid, request, &["--fail-fast"]);
        assert_eq!(clean.status.code(), Some(0), "{clean:?}");
        let report_value: Value = serde_json::from_slice(&clean.stdout).unwrap();
        assert_eq!(report_value["targets"], json!([{"name": "healthy", "verdict": "accepted"}]));
    }
}

#[test]
fn a_reference_to_an_axiom_the_policy_skipped_names_the_policy() {
    // permitted_axioms leaves out `witness`, which `healthy` uses: the policy, not the export's order, removed it.
    let output = check_with_targets("test_resources/RejectionReport/witness-not-permitted.json", EXPORT,
                                    "test_resources/RejectionReport/healthy-target.json");
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains("'healthy' references 'witness', which is not declared before it, or is an axiom that \
                             permitted_axioms does not admit"), "{stderr}");
}

// Real exports of the v4.36-machcsl-r24 toolchain (test_resources/KernelShapes/Shapes.lean says how they were made),
// checked with the configuration production runs the checker with: the Nat and String extensions on (a real export
// holds Nat literals, which the default configuration refuses), every axiom permitted, and unpermitted axioms skipped.
fn shape_records(shape: &str) -> Vec<Value> {
    std::fs::read_to_string(format!("test_resources/KernelShapes/{shape}.ndjson")).unwrap()
        .lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

fn inductive_blocks(records: &[Value]) -> Vec<&Vec<Value>> {
    records.iter().filter_map(|record| record["inductive"]["types"].as_array()).collect()
}

fn accepts_every_target(shape: &str, names: &[&str]) {
    let export = std::fs::read_to_string(format!("test_resources/KernelShapes/{shape}.ndjson")).unwrap();
    let request = format!("test_resources/KernelShapes/{shape}-targets.json");
    let expected: Vec<Value> = names.iter().map(|name| json!({"name": name, "verdict": "accepted"})).collect();
    for config in ["test_resources/KernelShapes/serial.json", "test_resources/KernelShapes/parallel.json"] {
        let output = check_with_targets(config, &export, &request);
        assert_eq!(output.status.code(), Some(0), "{shape} with {config}: {output:?}");
        let report_value: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report_value["targets"], json!(expected), "{shape} with {config}");
        assert_eq!(report_value["rejections"], json!({}), "{shape} with {config}");
    }
}

#[test]
fn a_real_export_with_a_nested_inductive_is_accepted() {
    let records = shape_records("nested");
    let nested = inductive_blocks(&records).into_iter().flatten()
        .filter(|ty| ty["numNested"].as_u64().is_some_and(|n| n > 0)).count();
    assert_eq!(nested, 1, "the fixture must hold a nested inductive");
    accepts_every_target("nested", &["Tree"]);
}

#[test]
fn a_real_export_with_a_mutual_inductive_block_is_accepted() {
    let records = shape_records("mutual");
    let mutual = inductive_blocks(&records).into_iter().filter(|types| types.len() > 1).count();
    assert_eq!(mutual, 1, "the fixture must hold a mutual inductive block");
    accepts_every_target("mutual", &["Even", "Odd"]);
}

#[test]
fn a_real_export_with_the_quotient_records_is_accepted() {
    let records = shape_records("quot");
    let quot = records.iter().filter(|record| record.get("quot").is_some()).count();
    assert_eq!(quot, 4, "the fixture must hold Quot, Quot.mk, Quot.lift and Quot.ind");
    accepts_every_target("quot", &["quotUse"]);
}

/// Each name record's full name, by its number.
fn record_names(records: &[Value]) -> HashMap<u64, String> {
    let mut names = HashMap::from([(0, String::new())]);
    for record in records {
        let Some(number) = record["in"].as_u64() else { continue };
        let (part, component) = match (&record["str"], &record["num"]) {
            (Value::Object(part), _) => (part, part["str"].as_str().unwrap().to_string()),
            (_, Value::Object(part)) => (part, part["i"].to_string()),
            _ => panic!("a name record that is neither str nor num: {record}"),
        };
        let prefix = &names[&part["pre"].as_u64().unwrap()];
        let name = if prefix.is_empty() { component } else { format!("{prefix}.{component}") };
        names.insert(number, name);
    }
    names
}

/// The `shape` export with one record changed by `edit`: the one record that `pick` finds. A record read and written
/// back unchanged must keep its bytes, so the edit is the only difference from the real export.
fn one_record_changed(
    shape: &str, pick: impl Fn(&Value, &HashMap<u64, String>) -> bool, edit: impl Fn(&mut Value, &HashMap<u64, String>),
) -> String {
    let text = std::fs::read_to_string(format!("test_resources/KernelShapes/{shape}.ndjson")).unwrap();
    let records = shape_records(shape);
    let names = record_names(&records);
    let mut picked = 0;
    let mut lines = Vec::new();
    for (line, record) in text.lines().zip(&records) {
        if !pick(record, &names) {
            lines.push(line.to_string());
            continue;
        }
        picked += 1;
        assert_eq!(serde_json::to_string(record).unwrap(), line, "a record written back must keep its bytes");
        let mut changed = record.clone();
        edit(&mut changed, &names);
        assert_ne!(&changed, record, "the edit must change the record");
        lines.push(serde_json::to_string(&changed).unwrap());
    }
    assert_eq!(picked, 1, "exactly one record of {shape} must be picked");
    lines.join("\n") + "\n"
}

fn refused_with_no_report(shape: &str, export: &str, why: &str) {
    let request = format!("test_resources/KernelShapes/{shape}-targets.json");
    for config in ["test_resources/KernelShapes/serial.json", "test_resources/KernelShapes/parallel.json"] {
        let output = check_with_targets(config, export, &request);
        assert_eq!(output.status.code(), Some(2), "{shape} with {config}: {output:?}");
        assert!(output.stdout.is_empty(), "{shape} with {config}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(why), "{shape} with {config}: {stderr}");
    }
}

#[test]
fn a_nested_export_whose_derived_recursor_differs_gives_no_report() {
    // Tree.rec_1, the recursor of the nested List Tree, with the right-hand sides of its two rules swapped. The checker
    // rebuilds Tree.rec_1 from Tree and must refuse the export's copy.
    let export = one_record_changed("nested", |record, names| {
        record["inductive"]["recs"].as_array().is_some_and(|recs| {
            recs.iter().any(|rec| names[&rec["name"].as_u64().unwrap()] == "Tree.rec_1")
        })
    }, |record, names| {
        let recs = record["inductive"]["recs"].as_array_mut().unwrap();
        let rec = recs.iter_mut().find(|rec| names[&rec["name"].as_u64().unwrap()] == "Tree.rec_1").unwrap();
        let rules = rec["rules"].as_array_mut().unwrap();
        let first = rules[0]["rhs"].take();
        rules[0]["rhs"] = rules[1]["rhs"].take();
        rules[1]["rhs"] = first;
    });
    refused_with_no_report("nested", &export, "derived recursor rule differs for Tree.rec_1");
}

#[test]
fn a_quot_export_whose_derived_record_differs_gives_no_report() {
    // Quot.ind with the type of Quot.mk. The checker rebuilds Quot.ind and must refuse the export's copy.
    let records = shape_records("quot");
    let names = record_names(&records);
    let named = |record: &Value, name: &str| {
        record["quot"]["name"].as_u64().is_some_and(|number| names[&number] == name)
    };
    let mk_type = records.iter().find(|record| named(record, "Quot.mk")).unwrap()["quot"]["type"].clone();
    let export = one_record_changed("quot", |record, _| named(record, "Quot.ind"),
                                    |record, _| record["quot"]["type"] = mk_type.clone());
    refused_with_no_report("quot", &export, "derived quotient type differs for Quot.ind");
}
