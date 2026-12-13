//! A deliberately tiny compiler adapter. Replace this module when integrating Proverb.
use crate::{Bytes, ChannelCompiler, Function, Program, hash, valid_name};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
mod llvm;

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

#[derive(Serialize, Deserialize)]
enum Op {
    Add(u64),
    Mul(u64),
    Call(String),
    IfZero(String, String),
}
fn erase(f: &Function) -> Result<Bytes> {
    let mut ops = vec![];
    for stmt in std::str::from_utf8(f.source())?.split('|') {
        let words = stmt.split_whitespace().collect::<Vec<_>>();
        let op = match words.as_slice() {
            ["add", n] => Op::Add(n.parse()?),
            ["mul", n] => Op::Mul(n.parse()?),
            ["call", name] if valid_name(name) => Op::Call(name.to_string()),
            ["ifzero", a, b] if valid_name(a) && valid_name(b) => {
                Op::IfZero(a.to_string(), b.to_string())
            }
            _ => bail!("invalid demo instruction {stmt:?}"),
        };
        ops.push(op);
    }
    Ok(serde_json::to_vec(&ops)?.into())
}

pub fn compiler() -> ChannelCompiler {
    let source_hash = blake3::hash(include_bytes!("demo.rs"));
    let (client, mut requests) =
        ChannelCompiler::channel(format!("demo-parser-json-1/{source_hash}"), 32);
    tokio::spawn(async move {
        while let Some(request) = requests.recv().await {
            let _ = request.reply.send(erase(&request.function));
        }
    });
    client
}

pub use llvm::Llvm;
