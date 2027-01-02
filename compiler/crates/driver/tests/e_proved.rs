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
    for (n,b) in [
        ("auto","_"),
        ("apply","|i,h| { let hit = ready(i,h); _ }"),
        ("cases","|i,h| { let hit = ready(i,h); match snap!(self)[i] { Slot::Init(v) => _, Slot::Uninit => unreachable(_), } }"),
        ("direct","|i,h| ready(i,h)"),
    ] {
        let code=src.replace("needs(full:", "needs(ready:").replace("self.len() ==> matches!(snap!(self)[i]", "self.len() ==> matches!(self[i]").replace("let x = snap!(self);", &format!("let full: @(forall |i: Nat| i < self.len() ==> matches!(snap!(self)[i], Slot::Init(_))) = {b};\n        let x = snap!(self);"));
        check(n,&code,&example);
    }
    check("snap",&src,&example.replace("matches!(s[i]", "matches!(snap!(s)[i]"));
}
