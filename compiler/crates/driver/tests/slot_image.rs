//! partial.slot.convert
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn finish_and_lend() {
    runs::runs(include_str!("slot-image/convert.prvb"));
}

#[test]
fn image_requires_a_filled_slot_of_the_right_type() {
    for program in [
        include_str!("slot-image/empty.prvb"),
        include_str!("slot-image/unknown.prvb"),
        include_str!("slot-image/wrong-type.prvb"),
        include_str!("slot-image/record.prvb"),
        include_str!("slot-image/option.prvb"),
    ] {
        runs::refused(program, "P0312", "reinterpret(s,");
    }
    runs::refused(
        include_str!("slot-image/reverse-loan.prvb"),
        "P0312",
        "view_mut_from",
    );
}

#[test]
fn proof_has_no_runtime_value() {
    runs::refused(include_str!("slot-image/runtime.prvb"), "P0200", "filled");
}

#[test]
fn trust_report_names_the_erased_function() {
    let w = workspace::Workspace::new();
    w.write("main.prvb", "fn main() {}");
    let out = w.run(&["check", "--trust-report", "report.json", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&std::fs::read(w.0.join("report.json")).unwrap()).unwrap();
    let row = report["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "std::partial::slot_image")
        .unwrap();
    assert_eq!(row["kind"], "bodyless");
    assert_eq!(
        row["source"]["reason"],
        "a filled slot stores its value at offset 0, and nothing else"
    );
    let sig: serde_json::Value =
        serde_json::from_str(row["signature_json"].as_str().unwrap()).unwrap();
    assert_eq!(sig["erased"], true);
}
