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

    let base=base.replace("open logic fn internal_opened", "pub open logic fn internal_opened");
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    let template=std::fs::read_to_string(root.join("std/partial.template")).unwrap();
    let more=template.split("// The derive names").nth(1).unwrap().split_once('\n').unwrap().1.split("//#each").next().unwrap();
    for n in ["derived.prvb","mix","gen","repeat_src.prvb"] {check(n,more,&read(n));}
    let test=read("repeat_src.prvb")+"\nfn main() -> u32 { let a = make<u32, 0>(); let b = make<u32, 4>(); if a.len()==0 && b.len()==4 {42} else {0} }";
    w.write("test.prvb",test);
    report("run",w.run(&["run","--std","std","test.prvb"]));
}
