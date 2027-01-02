#[path = "common/workspace.rs"]
mod workspace;
fn report(name:&str, o:std::process::Output) {
    let msg=String::from_utf8_lossy(&o.stderr);
    println!("=== {name} {}\n{}",o.status,msg.find("error[").map_or(if o.status.success(){""}else{&msg},|i|&msg[i..]));
}
#[test]
fn loans() {
    let w=workspace::Workspace::new();
    let root=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let probes=root.join("e-probe");
    let read=|p:&str| std::fs::read_to_string(probes.join(p)).unwrap();
    let base=std::fs::read_to_string(root.join("std/partial.prvb")).unwrap();
    let std=w.0.join("std");
    assert!(std::process::Command::new("cp").arg("-R").arg(root.join("std")).arg(&std).status().unwrap().success());
    let extra="\nuse foundation::mem::{same_array, view_mut_from};\nuse foundation::logical::trans;\n";

    let base=base+extra;
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    for n in ["array2c","array2d"] { check(n,"",&read(n)); }
    for n in ["loop2c","loop2d","loop2e"] { check(n,&read(n),&read("repeat_src.prvb")); }
    let laws=read("arrlaws");
    for name in ["arrproved","arrinline"] { check(name,&read(name),&read("testloan").replace("use std::partial::Slot;", "").split("fn main").last().map(|s|format!("fn main{s}")).unwrap()); }
    let bridge=laws+&read("bridge");
    check("manualderive",&bridge,&read("public"));
    check("congr",&bridge,&read("public").replace("let h = internal_array_returns<u32, 2>(v.data);\n        _","let h = internal_array_returns<u32, 2>(v.data);\n        std::logical::congr(h, |xs: Snap<[u32; 2]>| Row { data: xs })"));
}
