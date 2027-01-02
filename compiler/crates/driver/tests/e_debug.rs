#[path = "common/workspace.rs"]
mod workspace;
use proverb_resolve::{resolve, PackageSource};
#[test]
fn partial() {
    let w=workspace::Workspace::new();
    let src=include_str!("slot-image/array-field.prvb");
    let r=resolve(PackageSource::from_example(src));
    let f=r.world.files.iter().find(|f| f.text.contains("struct Row")).unwrap();
    let s=f.text.replace("#[derive(Partible)]","").replace("struct Row","pub struct Row").replace(" { data:", " { pub data:").replace(" , flag :", " , pub flag :");
    println!("SOURCE {s}");
    for (name,text) in [("expanded",s),("swapped",src.replace("data: [u32; 2], flag: u8","flag: u8, data: [u32; 2]")),("only",src.replace(", flag: u8","").replace("row.flag.write(3);",""))] {
        w.write("test.prvb",text);
        let o=w.run(&["check","test.prvb"]);
        println!("=== {name} {}\n{}",o.status,String::from_utf8_lossy(&o.stderr));
    }
}
