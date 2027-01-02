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
    for n in ["read5","proof5","isolated","bothbare","abs"] { check(n,&read(n),&ready); }
    let test=read("isolated");
    check("strategy",&test.replace("first, one, _, _","first, one, prove!(_) by |g: Goal| g.check(), prove!(_) by |g: Goal| g.check()"),&ready);
    check("front",&test.replace("        forward:", "        rev: @(forall |y: Snap<[T]>| reinterprets<[T], [Slot<T>]>(y, write(y))),\n        forward:").replace("one, _, _)","one, rev, _)"),&ready);
    check("back",&test.replace("        forward:", "        fwd: @(forall |y: Snap<[T]>| reinterprets<[Slot<T>], [T]>(write(y), y)),\n        forward:").replace("one, _, _)","one, _, fwd)"),&ready);
}
