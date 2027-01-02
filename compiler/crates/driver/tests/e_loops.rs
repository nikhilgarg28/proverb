#[path = "common/workspace.rs"]
mod workspace;
#[test]
fn probe() {
    let w=workspace::Workspace::new();
    let root=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../e-probe");
    let mut files:Vec<_>=std::fs::read_dir(root).unwrap().map(|p|p.unwrap().path()).collect();
    files.sort();
    for p in files {
        if p.extension().is_none_or(|e|e!="prvb") {continue}
        let n=p.file_name().unwrap().to_str().unwrap();
        if !matches!(n,"array_loop.prvb"|"empty.prvb"|"repeat.prvb"|"slice_loop.prvb"|"repeat_src.prvb"|"nothing.prvb"|"implicit.prvb"|"explicit.prvb"|"slice2.prvb"|"loan2.prvb"|"arraylaws.prvb"|"slicelaw.prvb"|"write.prvb"|"slicepoint.prvb") {continue}
        w.write(n,std::fs::read(&p).unwrap());
        let o=w.run(&["check",n]);
        let msg=String::from_utf8_lossy(&o.stderr); println!("=== {n} {}\n{}",o.status,msg.find("error[").map_or("",|i|&msg[i..]));
    }
}
