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
    let base=base;
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    let example=std::fs::read_to_string(root.join("litmus/partial/finish-slice.accept.prvb")).unwrap();
    let src=read("factored2");
    let other=read("clean2");
    let prg=include_str!("slot-image/slice-loop.prvb");
    check("lib",&src,&example);
    check("loop",&src,prg);
    check("fallback",&other,prg);
    check("original",&other,&read("testloan"));
    let ir=read("slice_ir").replace("let mut a =", "let mut a: [Slot<u32>; 1] =").replace("matches!(snap!(s)[i]", "matches!(s[i]");
    check("ir",&other,&ir);
    let changed=ir.replace("let read =", "let again: @(forall |i: Nat| i < s.len() ==> matches!(s[i], Slot::Init(_))) = |i,h| { let hit: @(matches!(snap!(s)[i], Slot::Init(_))) = _; _ }; let read =");
    check("again",&other,&changed);
    let loan=read("slice_reborrow").replace("matches!(snap!(s)[i]", "matches!(s[i]");
    check("borrow",&other,&loan);
    check("loop1",&other,&read("slicetest").replace("matches!(snap!(a)[j]", "matches!(a[j]"));
}
