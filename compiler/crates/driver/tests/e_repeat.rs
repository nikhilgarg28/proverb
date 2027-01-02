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
    let base=base.replace("open logic fn slot_values", "pub open logic fn slot_values");
    let base=base+extra;
    let check=|name:&str,src:&str,prg:&str|{
        w.write("std/partial.prvb",base.clone()+src);
        w.write("test.prvb",prg);
        report(name,w.run(&["check","--std","std","test.prvb"]));
    };
    let ready=read("shared.prvb");
    check("array","",&read("array2"));
    check("manual","",&read("hand"));
    for name in ["loop2","loop3"] {
        let src=read(name);
        check(name,&src,&ready);
        check("use",&src,&read("repeat_src.prvb"));
        check("plain",&src.replace("T::Partial","Partial<T>"),&ready);
        let more=src.replace("let here = wrap(snap!(item));","let here = v;").replace("a[i].write(item);","a[i].write(item);");
        check("constant",&more,&ready);
    }
}
