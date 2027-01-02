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
    for n in ["array","slice","byhand","nothing.prvb"] {
        let src=read(n);
        w.write("trial.prvb",src.as_bytes());
        report(n,w.run(&["check","trial.prvb"]));
        if n=="nothing.prvb" {
            for rep in ["snap!([Slot::Uninit; N])","[Slot<T>::Uninit; N]","{ let x: Snap<Slot<T>> = Slot::Uninit; [x; N] }","snap!([Slot<T>::Uninit; N])"] {
                w.write("trial.prvb",src.replacen("[Slot::Uninit; N]",rep,1));
                report(rep,w.run(&["check","trial.prvb"]));
            }
        }
    }
    w.write("shared.prvb",read("shared.prvb"));
    let base=std::fs::read_to_string(root.join("std/partial.prvb")).unwrap();
    let std=w.0.join("std");
    assert!(std::process::Command::new("cp").arg("-R").arg(root.join("std")).arg(&std).status().unwrap().success());
    let extra="\nuse foundation::mem::{same_array, view_mut_from};\nuse foundation::logical::trans;\n";
    let src=read("loop");
    for (n,source) in [("loop",src.clone()),("prefix",src.split("fn repeat").next().unwrap().to_string()),("repeat",src.replace("T::Partial","Partial<T>"))] {
        w.write("std/partial.prvb",base.clone()+extra+&source);
        report(n,w.run(&["check","--std","std","shared.prvb"]));
    }
}
