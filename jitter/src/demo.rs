//! A small unary language used by the example CLI and engine tests.
use crate::{Bytes, Function, Program, hash, valid_name};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;
mod native;

pub const EXAMPLE: &str = include_str!("../examples/demo.jit");
pub fn program(text: &str) -> Result<Program> {
    let mut sources = BTreeMap::new();
    for line in text.lines() {
        let line = line.split('#').next().unwrap().trim();
        if line.is_empty() {
            continue;
        }
        let (name, body) = line.split_once('=').context("expected name = expression")?;
        let name = name.trim().to_string();
        ensure!(
            sources
                .insert(name.clone(), Bytes::from(body.trim().as_bytes()))
                .is_none(),
            "duplicate {name}"
        );
    }
    // In this language every declaration has the same fixed type. No inlining.
    let names = sources.keys().cloned().collect::<Vec<_>>().join("\n");
    Program::new(
        sources,
        hash(&[b"demo:u64->u64/wrapping", names.as_bytes()]),
    )
}

enum Op<'a> {
    Add(u64),
    Mul(u64),
    Call(&'a str),
    IfZero(&'a str, &'a str),
}
fn parse(f: &Function) -> Result<Vec<Op<'_>>> {
    let mut ops = vec![];
    for stmt in std::str::from_utf8(f.source())?.split('|') {
        let words = stmt.split_whitespace().collect::<Vec<_>>();
        let op = match words.as_slice() {
            ["add", n] => Op::Add(n.parse()?),
            ["mul", n] => Op::Mul(n.parse()?),
            ["call", name] if valid_name(name) => Op::Call(name),
            ["ifzero", a, b] if valid_name(a) && valid_name(b) => Op::IfZero(a, b),
            _ => bail!("invalid demo instruction {stmt:?}"),
        };
        ops.push(op);
    }
    Ok(ops)
}

pub use native::Native;
