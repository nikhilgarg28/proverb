//! Compile the shipped modules with the same raw parser used for source
//! files. The target may still specialize individual files before use.
use std::fmt::Write;
use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let dir = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let mut index = String::new();
    for (name, files) in [
        ("FOUNDATION_FILES", proverb_std::FOUNDATION_FILES),
        ("FILES", proverb_std::FILES),
    ] {
        writeln!(index, "static {name}: &[&[u8]] = &[").unwrap();
        for (i, (_, text)) in files.iter().enumerate() {
            let data = proverb_syntax::parse_module(text)
                .encode_clean()
                .unwrap_or_default();
            let file = format!("{name}-{i}.bin");
            std::fs::write(dir.join(&file), data).unwrap();
            writeln!(
                index,
                r#"include_bytes!(concat!(env!("OUT_DIR"), "/{file}")),"#
            )
            .unwrap();
        }
        index.push_str("];\n");
    }
    std::fs::write(dir.join("syntax.rs"), index).unwrap();
}
