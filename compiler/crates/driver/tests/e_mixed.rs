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
    let extra="\nuse foundation::mem::view_mut_from;\n\n";

    let base=if base.contains("fn written_slots") {base} else {base+"\nuse foundation::logical::trans;\n"};
    let base=base+extra;
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    let example=std::fs::read_to_string(root.join("litmus/partial/finish-slice.accept.prvb")).unwrap();
    let src=read("exfullright");
    let mixed=read("expanded");
    check("mixed","",&mixed);
    check("point","",&mixed.replace("out # (eq , _ , _ )", "out # (eq , point0 , _ )"));
    check("scalar","",&mixed.replace("let same1 :", "let scalar: @(v.flag === S::partial::internal_slot_value<u8>(S::partial::Slot::Init(v.flag), _)) = _; let same1 :"));
    check("tag",&src,&example);
    check("loan",&src,&read("testloan"));
    check("loop",&src,&read("slicetest"));
}
