use std::{env, process::Command};
fn main() {
    let out = env::var("OUT_DIR").unwrap();
    let run = |c: &mut Command| assert!(c.status().unwrap().success());
    run(Command::new("cc").args(["-O3", "-fPIC", "-c", "src/hosted.c", "-o"]).arg(format!("{out}/hosted.o")));
    run(Command::new("ar").args(["crs"]).arg(format!("{out}/libhosted.a")).arg(format!("{out}/hosted.o")));
    println!("cargo::rustc-link-search=native={out}\ncargo::rustc-link-lib=static=hosted");
}
