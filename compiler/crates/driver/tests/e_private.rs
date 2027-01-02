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
    let laws=read("arrlaws");
    let bridge=laws.clone()+&read("bridge");
    check("derive",&bridge,&read("derived.prvb"));
    check("laws",&bridge,&ready);
    check("generic",&bridge,&read("derived.prvb").replace("Row { data: [u32; 2] }","Row<const N: usize> { data: [u32; N] }").split("fn first").next().unwrap());

    for name in ["simple","all","eq"] {
        check(name,&(laws.clone()+&read(name)),&ready);
    }
    let write=read("newwrite");
    check("write",&write,&ready);
    let example=std::fs::read_to_string(root.join("litmus/partial/finish-slice.accept.prvb")).unwrap();
    for name in ["newread","otherread"] {
        let src=read(name);
        check(name,&src,&ready);
        let whole=src+&write.replace("use foundation::mem::{map_slice, map_slice_at, USIZE_MAX};","").replace("use foundation::logical::{length, snapshots};","")+&read("mut2");
        check("both",&whole,&example);
    }

    check("array","",&read("array2"));
    check("manual","",&read("hand"));
    for name in ["loop2","loop3"] {
        let src=read(name);
        check(name,&src,&ready);
        check("use",&src,&read("repeat_src.prvb"));

        let more=src.replace("let here = wrap(snap!(item));","let here = v;").replace("a[i].write(item);","a[i].write(item);");
        check("constant",&more,&ready);
    }
}
