use object::write::{Object, StandardSection, Symbol, SymbolSection};
use object::{Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolKind, SymbolScope};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn object(result: u32) -> Vec<u8> {
    let mut object = Object::new(
        BinaryFormat::MachO,
        Architecture::Aarch64,
        Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    let body: Vec<_> = [0x52800000 | (result << 5), 0xd65f03c0u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    object.append_section_data(text, &body, 4);
    object.add_symbol(Symbol {
        name: b"main".to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    object.write().unwrap()
}

fn command(output: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_proverb-link"));
    command
        .args([
            "--target",
            "aarch64-apple-darwin",
            "--entry",
            "_main",
            "--content-addressed",
            "-o",
        ])
        .arg(output);
    command
}

fn streamed(input: &[u8], base: &Path, object: &Path, output: &Path) -> std::process::Output {
    let mut child = command(output)
        .args(["--previous"])
        .arg(base)
        .arg("--section-delta-v1")
        .arg(object)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn mach_o_uses_authenticated_predecessor_bytes_and_recovers_from_a_stale_delta() {
    let work = tempfile::tempdir().unwrap();
    let write = |bytes: &[u8]| {
        let path = work.path().join(format!("{}.o", blake3::hash(bytes)));
        fs::write(&path, bytes).unwrap();
        path
    };
    let base = work.path().join("base");
    let cold = work.path().join("cold");
    let edited = object(43);
    let edited_path = write(&edited);
    assert!(
        command(&base)
            .arg(write(&object(42)))
            .status()
            .unwrap()
            .success()
    );
    assert!(command(&cold).arg(&edited_path).status().unwrap().success());
    let expected = fs::read(cold).unwrap();
    let base_bytes = fs::read(&base).unwrap();
    let ret = 0xd65f03c0u32.to_le_bytes();
    let old_ret = base_bytes
        .windows(4)
        .position(|bytes| bytes == ret)
        .unwrap();
    let new_ret = edited.windows(4).position(|bytes| bytes == ret).unwrap();
    let mut delta = blake3::hash(&base_bytes).as_bytes().to_vec();
    delta.extend(0u64.to_le_bytes());
    delta.extend((edited.len() as u64).to_le_bytes());
    delta.push(0);
    delta.extend((new_ret as u64).to_le_bytes());
    delta.extend(&edited[..new_ret]);
    delta.push(1);
    delta.extend(4u64.to_le_bytes());
    delta.extend((old_ret as u64).to_le_bytes());
    delta.push(0);
    delta.extend(((edited.len() - new_ret - 4) as u64).to_le_bytes());
    delta.extend(&edited[new_ret + 4..]);

    fs::remove_file(&edited_path).unwrap();
    let warm = work.path().join("warm");
    let run = streamed(&delta, &base, &edited_path, &warm);
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(fs::read(&warm).unwrap(), expected);

    delta[0] ^= 1;
    let rejected = streamed(&delta, &base, &edited_path, &warm);
    assert!(!rejected.status.success());
    assert_eq!(fs::read(&warm).unwrap(), expected);
    fs::write(&edited_path, &edited).unwrap();
    assert!(
        streamed(&delta, &base, &edited_path, &warm)
            .status
            .success()
    );
    assert_eq!(fs::read(&warm).unwrap(), expected);
}
