//! How a command ends. The process that says so may be the daemon, so a
//! command returns it and leaves the rest to `main`.
use std::{path::PathBuf, process};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitCode(u8);

impl ExitCode {
    pub const SUCCESS: Self = Self(0);
    pub const FAILURE: Self = Self(1);
}

impl From<u8> for ExitCode {
    fn from(code: u8) -> Self {
        Self(code)
    }
}

impl From<ExitCode> for u8 {
    fn from(code: ExitCode) -> Self {
        code.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Exit(ExitCode),
    /// Go on as this program, with the terminal of the command.
    Run(PathBuf),
}

impl From<ExitCode> for Outcome {
    fn from(code: ExitCode) -> Self {
        Self::Exit(code)
    }
}

impl Outcome {
    pub fn finish(self) -> process::ExitCode {
        let program = match self {
            Self::Exit(code) => return process::ExitCode::from(code.0),
            Self::Run(program) => program,
        };
        let mut command = process::Command::new(&program);
        #[cfg(unix)]
        let e = std::os::unix::process::CommandExt::exec(&mut command);
        #[cfg(not(unix))]
        let e = match command.status() {
            Ok(status) => {
                let code = status.code().and_then(|code| u8::try_from(code).ok());
                return process::ExitCode::from(code.unwrap_or(1));
            }
            Err(e) => e,
        };
        eprintln!(
            "error[P0903]: cannot run {}: {e}\nhelp: Check the executable and host toolchain.",
            program.display()
        );
        process::ExitCode::FAILURE
    }
}
