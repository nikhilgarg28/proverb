//! Split the Lean export at build time. Only closed kernel definitions
//! are independent of the order of interning the prelude's store ids.
#[path = "src/proof_kernel/syntax.rs"]
mod syntax;

use serde::Deserialize;
use std::{fs, path::PathBuf};

#[derive(Deserialize)]
struct Export<'a> {
    #[serde(borrow)]
    definitions: &'a serde_json::value::RawValue,
}

fn main() {
    const SOURCE: &str = "../../../litmus-chapter13/prelude.json";
    println!("cargo:rerun-if-changed={SOURCE}");
    println!("cargo:rerun-if-changed=src/proof_kernel/syntax.rs");
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let mut json = fs::read_to_string(SOURCE).expect("the exported prelude");
    let raw = serde_json::from_str::<Export>(&json)
        .unwrap()
        .definitions
        .get();
    let defs: Vec<syntax::Definition> = serde_json::from_str(raw).unwrap();
    let image = syntax::encode_definitions(&defs).unwrap();
    // Keep the order and spelling of every other field, including terms
    // whose first occurrence determines their id.
    let start = raw.as_ptr() as usize - json.as_ptr() as usize;
    json.replace_range(start..start + raw.len(), "[]");
    fs::write(out.join("prelude.json"), json).unwrap();
    fs::write(out.join("definitions.bin"), image).unwrap();
}
