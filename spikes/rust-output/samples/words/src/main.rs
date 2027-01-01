use helpers::answer;
use memchr::memchr;

fn run() -> u32 {
    let bytes = [10u8, 11u8, 12u8, 13u8];
    match memchr(12, &bytes[..]) {
        Some(i) => answer(i as u32),
        None => 1,
    }
}

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(run() as u8)
}

#[cfg(panic = "unwind")]
compile_error!("Proverb requires panic = abort in the workspace root");
