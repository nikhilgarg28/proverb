//! Writes what Cargo says of the machine this compiler is built for, as a
//! line of `src/targets.txt`.

fn main() {
    let of = |name: &str| std::env::var(name).unwrap_or_default();
    let columns = [
        ("ARCH", ""),
        ("VENDOR", ""),
        ("OS", ""),
        ("ENV", ""),
        ("ABI", ""),
        ("FAMILY", ""),
        ("FEATURE", ""),
        // the pointer's own width follows the pointer width
        ("HAS_ATOMIC", "ptr"),
        ("POINTER_WIDTH", ""),
        ("ENDIAN", ""),
    ];
    let mut row = of("TARGET");
    for (name, left_out) in columns {
        let values = of(&format!("CARGO_CFG_TARGET_{name}"));
        let values: Vec<&str> = values.split(',').filter(|v| *v != left_out).collect();
        row = format!("{row}\t{}", values.join(","));
    }
    let out = std::path::Path::new(&of("OUT_DIR")).join("host.txt");
    std::fs::write(out, row).expect("the build directory can be written");
    println!("cargo::rerun-if-changed=build.rs");
}
