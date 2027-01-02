use std::{path::Path, process::Command, fs};
#[test]
fn variants() {
    let root=Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap();
    let dir=root.join("trial-d");
    assert!(Command::new("cp").args(["-R","std","trial-d/std"]).current_dir(&root).status().unwrap().success());
    fs::copy(dir.join("base.txt"),dir.join("std/partial.prvb")).unwrap();
    for f in ["litmus/partial/finish.accept.prvb","trial-d/wrapper.prvb","trial-d/manual.prvb","trial-d/after0.prvb","trial-d/after1.prvb","trial-d/after2.prvb","trial-d/after3.prvb","trial-d/after4.prvb","trial-d/through.prvb","litmus/partial/drop.accept.prvb","litmus/partial/derive-with-enum-field.accept.prvb"] {
        let out=Command::new(env!("CARGO_BIN_EXE_proverb")).current_dir(&root).args(["check","--std","trial-d/std",f]).output().unwrap();
        eprintln!("PROBE {f} {}\n{}{}",out.status,String::from_utf8_lossy(&out.stdout),String::from_utf8_lossy(&out.stderr));
    }
    fs::remove_dir_all(dir.join("std")).unwrap();
}
