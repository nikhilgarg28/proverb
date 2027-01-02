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

#[test]
fn slot_array_round_trip_erases() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        r#"
fn back<T: ?Discard + ?Send, const N: usize>(a: [T; N]) -> [T; N] {
    a.open().finish()
}

pub extern fn array_loan(seed: u32) -> u32 {
    let mut a = [0u32].open();
    a.finish_mut()[0] = seed;
    a.finish_ref()[0]
}

pub extern fn round_trip(seed: u32) -> u32 {
    let a = back<u32, 3>([3u32, 4u32, seed]);
    a[2]
}
"#,
    );
    let out = w.run(&[
        "build",
        "main.prvb",
        "--profile=release",
        "--backend=llvm",
        "--emit=llvm-ir",
        "-o",
        "array.ll",
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let ir = std::fs::read_to_string(w.0.join("array.ll")).unwrap();
    for name in ["@round_trip(", "@array_loan("] {
        let (_, rest) = ir.split_once(name).unwrap();
        let (body, _) = rest.split_once("\n}").unwrap();
        let mut ops = body.lines().filter(|line| line.starts_with("  "));
        assert!(
            ops.next().unwrap().trim().starts_with("ret i32 %"),
            "{body}"
        );
        assert!(ops.next().is_none(), "{body}");
    }
}

#[test]
fn finish_after_separate_writes() {
    let source = include_str!("slot-image/separate-writes.prvb");
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    runs::refused(&source.replace("a[1].write(6);", ""), "P0312", "let one");
}

#[test]
fn fill_array_and_reborrow_after_a_write() {
    runs::runs(include_str!("slot-image/array-loop.prvb"));
}

#[test]
fn repeat_a_fresh_partial_at_a_parameter_length() {
    runs::runs(include_str!("slot-image/repeat.prvb"));
}

#[test]
fn derive_keeps_array_fields_indexable() {
    let source = include_str!("slot-image/array-field.prvb");
    runs::runs(source);
    runs::refused(
        &source.replace("row.flag.write(3);", ""),
        "P0312",
        "row.finish()",
    );
    let swapped = source.replace("data: [u32; 2], flag: u8", "flag: u8, data: [u32; 2]");
    let w = workspace::Workspace::new();
    w.write("main.prvb", swapped);
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn fill_slice_and_borrow() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        include_str!("../../../../litmus/partial/finish-slice.accept.prvb"),
    );
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    runs::runs(include_str!("slot-image/slice-loop.prvb"));
}
