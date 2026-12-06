use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SymbolFlags, SymbolKind, SymbolScope,
    macho,
};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn named_object(name: &str, result: u32) -> Vec<u8> {
    function(name, &[0x52800000 | (result << 5), 0xd65f03c0], false)
}

fn function(name: &str, words: &[u32], branch: bool) -> Vec<u8> {
    let mut object = Object::new(
        BinaryFormat::MachO,
        Architecture::Aarch64,
        Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    let body: Vec<_> = words.iter().copied().flat_map(u32::to_le_bytes).collect();
    object.append_section_data(text, &body, 4);
    let symbol = |name: &str, section| Symbol {
        name: name.as_bytes().to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section,
        flags: SymbolFlags::None,
    };
    object.add_symbol(symbol(name, SymbolSection::Section(text)));
    if branch {
        let target = object.add_symbol(symbol("retained", SymbolSection::Undefined));
        object
            .add_relocation(
                text,
                Relocation {
                    offset: 4,
                    symbol: target,
                    addend: 0,
                    flags: RelocationFlags::MachO {
                        r_type: macho::ARM64_RELOC_BRANCH26,
                        r_pcrel: true,
                        r_length: 2,
                    },
                },
            )
            .unwrap();
    }
    object.write().unwrap()
}

fn object(result: u32) -> Vec<u8> {
    named_object("main", result)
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

#[test]
fn mach_o_replays_same_size_text_and_keeps_the_audited_branch_instruction() {
    let work = tempfile::tempdir().unwrap();
    let write = |bytes: &[u8]| {
        let path = work.path().join(format!("{}.o", blake3::hash(bytes)));
        fs::write(&path, bytes).unwrap();
        path
    };
    let base = work.path().join("base");
    let warm = work.path().join("warm");
    let cold = work.path().join("cold");
    let cache = work.path().join("cache");
    let caller = |result: u32, branch| {
        function(
            "main",
            &[
                0xa9bf_7bfd,
                branch,
                0x5280_0000 | (result << 5),
                0xa8c1_7bfd,
                0xd65f_03c0,
            ],
            true,
        )
    };
    let retained = named_object("retained", 0);
    let untouched = write(&retained);
    let edited = write(&caller(43, 0x9400_0000));
    assert!(
        command(&base)
            .arg("--cache-dir")
            .arg(&cache)
            .arg(write(&caller(42, 0x9400_0000)))
            .arg(&untouched)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        command(&cold)
            .arg("--audit")
            .args([&edited, &untouched])
            .status()
            .unwrap()
            .success()
    );

    fs::remove_file(&untouched).unwrap();
    let relink = |input: &Path| {
        command(&warm)
            .arg("--cache-dir")
            .arg(&cache)
            .arg("--stats")
            .arg("--previous")
            .arg(&base)
            .arg(input)
            .arg(&untouched)
            .output()
            .unwrap()
    };
    let run = relink(&edited);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(run.status.success(), "{stderr}");
    assert!(stderr.contains("patched 1 of 2 Mach-O objects"), "{stderr}");
    let expected = fs::read(&cold).unwrap();
    assert_eq!(fs::read(&warm).unwrap(), expected);

    fs::write(&untouched, &retained).unwrap();
    let check = |path: &Path| {
        Command::new(env!("CARGO_BIN_EXE_proverb-link"))
            .args([
                "--target",
                "aarch64-apple-darwin",
                "--entry",
                "_main",
                "--content-addressed",
                "--check-image",
            ])
            .arg(&warm)
            .args([path, &untouched])
            .output()
            .unwrap()
    };
    assert!(check(&edited).status.success());
    let stale_image = check(&write(&caller(45, 0x9400_0000)));
    assert!(!stale_image.status.success());
    assert!(String::from_utf8_lossy(&stale_image.stderr).contains("full object audit"));
    let bad_branch = relink(&write(&caller(44, 0x9400_0001)));
    assert_eq!(bad_branch.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad_branch.stderr).contains("unsupported ARM64 relocation"));
    assert_eq!(fs::read(&warm).unwrap(), expected);
    let bad = relink(&write(&named_object("fail", 43)));
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("missing Mach-O entry"));
    assert_eq!(fs::read(&warm).unwrap(), expected);

    let state = cache.join(format!(
        "overlay-state-v1-{}",
        blake3::hash(&fs::read(&base).unwrap())
    ));
    fs::write(state, b"damaged state").unwrap();
    let refreshed = write(&caller(44, 0x9400_0000));
    let run = relink(&refreshed);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(run.status.success(), "{stderr}");
    assert!(stderr.contains("linked target executable"), "{stderr}");
    assert!(
        command(&cold)
            .arg("--audit")
            .args([&refreshed, &untouched])
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(&warm).unwrap(), fs::read(&cold).unwrap());
}
