// `to_bits` and `as` are one operation in the compiler's tree, and not in Rust.
fn half(b: u64) -> u64 {
    let f = f64::from_bits(b);
    f.to_bits()
}

fn run() -> u32 {
    // a conversion by value rounds this one
    if half(4612811918334230529) != 4612811918334230529 {
        return 1;
    }
    if 2.5f64.to_bits() != 4612811918334230528 {
        return 2;
    }
    if 200u32 as u8 != 200 {
        return 3;
    }
    7
}

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(run() as u8)
}

#[cfg(panic = "unwind")]
compile_error!("Proverb requires panic = abort in the workspace root");
