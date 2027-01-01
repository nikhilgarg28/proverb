mod ffi {
    unsafe extern "C" {
        pub(super) fn native_answer() -> u32;
    }
}

fn native_answer() -> u32 {
    // SAFETY: answer.h declares a no-argument function returning uint32_t.
    // The trusted declaration says it only returns a number.
    unsafe { ffi::native_answer() }
}
fn run() -> u32 {
    native_answer()
}

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(run() as u8)
}

#[cfg(panic = "unwind")]
compile_error!("Proverb requires panic = abort in the workspace root");
