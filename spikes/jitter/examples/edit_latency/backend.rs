use anyhow::{Result, ensure};
use async_trait::async_trait;
use jitter::{Bytes, Codegen, Compiler, Function, Priority};
use std::{
    io::Write,
    process::{Command, Stdio},
};

// The full Rust frontend runs inside the rustc process in emit. This stage
// passes a complete, independently compilable Rust source unit through.
pub struct Source;
#[async_trait]
impl Compiler for Source {
    fn identity(&self) -> &str {
        "standalone-rust-source-v1"
    }
    async fn compile(&self, f: Function, _: Priority) -> Result<Bytes> {
        Ok(f.source().into())
    }
}
pub struct Rustc {
    pub exe: String,
    pub flags: Vec<String>,
    pub id: String,
}
impl Codegen for Rustc {
    fn identity(&self) -> &str {
        &self.id
    }
    fn emit(&self, _: &Function, source: &[u8]) -> Result<Vec<u8>> {
        let mut child = Command::new(&self.exe)
            .args(&self.flags)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(source)?;
        let out = child.wait_with_output()?;
        ensure!(out.status.success(), "rustc failed");
        Ok(out.stdout)
    }
}
