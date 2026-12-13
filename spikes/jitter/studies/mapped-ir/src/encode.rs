//! PIR1, identical to the original scalar experiment. All ids are local
//! to this particular program. Fail on shapes the schema cannot express.
use crate::format::{MODES, OPS, TYPES};
use anyhow::{Context, Result, bail, ensure};
use proverb_erase::*;
use proverb_target::Target;
use std::collections::HashMap;

fn index<T: PartialEq>(table: &[T], x: &T) -> Result<u8> {
    Ok(table
        .iter()
        .position(|v| v == x)
        .context("unsupported tag")?
        .try_into()?)
}

fn var(mut v: u32, b: &mut Vec<u8>) {
    while v >= 128 {
        b.push(v as u8 | 128);
        v >>= 7;
    }
    b.push(v as u8);
}

fn local(p: &Place) -> Result<u8> {
    let Root::Local(id) = p.root else {
        bail!("static")
    };
    ensure!(p.path.is_empty(), "projected place");
    Ok(id.0.try_into()?)
}

fn operand(x: &Operand, b: &mut Vec<u8>) -> Result<()> {
    match x {
        Operand::Read(p) => {
            let n = local(p)?;
            ensure!(n < 128, "wide operand");
            b.push(n);
        }
        Operand::Bool(v) => b.push(252 + u8::from(*v)),
        Operand::U32(v) if *v < 124 => b.push(128 + *v as u8),
        Operand::U32(v) => {
            b.push(254);
            var(*v, b);
        }
        _ => bail!("unsupported operand"),
    }
    Ok(())
}

fn statement(s: &Stmt, b: &mut Vec<u8>) -> Result<()> {
    match s {
        Stmt::Block(ids) => {
            ensure!(ids.len() < 32, "wide block");
            b.push(ids.len() as u8);
            for i in ids {
                b.push(i.0.try_into()?);
            }
        }
        Stmt::If(x, t, f) => {
            b.push(32);
            operand(x, b)?;
            b.extend([u8::try_from(t.0)?, u8::try_from(f.0)?]);
        }
        Stmt::Loop(id, body) => b.extend([33, (*id).try_into()?, body.0.try_into()?]),
        Stmt::Break(id) => b.extend([34, (*id).try_into()?]),
        Stmt::Continue(id) => b.extend([35, (*id).try_into()?]),
        Stmt::End(id) => b.extend([36, id.0.try_into()?]),
        Stmt::Return(x) => {
            b.push(37);
            operand(x, b)?;
        }
        Stmt::Assert(x) => {
            b.push(38);
            operand(x, b)?;
        }
        Stmt::Assign(p, v) => {
            let d = local(p)?;
            match v {
                Value::Use(x) => {
                    b.extend([39, d]);
                    operand(x, b)?;
                }
                Value::Call(id, args) => {
                    b.extend([40, d]);
                    var((*id).try_into()?, b);
                    b.push(args.len().try_into()?);
                    for a in args {
                        let Arg::Value(x) = a else {
                            bail!("indirect argument")
                        };
                        operand(x, b)?;
                    }
                }
                Value::Prim(op, mode, x, y) => {
                    b.extend([64 + index(&MODES, mode)? * 16 + index(&OPS, op)?, d]);
                    operand(x, b)?;
                    operand(y, b)?;
                }
                _ => bail!("unsupported value"),
            }
        }
        _ => bail!("unsupported statement"),
    }
    Ok(())
}

#[derive(Default)]
pub struct Encoder {
    offsets: Vec<u32>,
    code: Vec<u8>,
}

impl Encoder {
    // Append a record in a single pass over owned statements. Reuse the two
    // scratch buffers so small functions need no individual heap allocation.
    pub fn append(&mut self, f: &Function, out: &mut Vec<u8>) -> Result<()> {
        ensure!(
            f.linkage == Linkage::Internal
                && f.params
                    .iter()
                    .enumerate()
                    .all(|(i, p)| p.local.0 == i && p.mode == Mode::Value),
            "unsupported signature"
        );
        let count = u8::try_from(f.statements.len())?;
        self.offsets.clear();
        self.code.clear();
        self.offsets.push(0);
        for s in &f.statements {
            statement(s, &mut self.code)?;
            self.offsets.push(self.code.len().try_into()?);
        }
        let width = match self.code.len() {
            0..=255 => 1,
            256..=65535 => 2,
            _ => 4,
        };
        out.extend([
            f.params.len().try_into()?,
            f.locals.len().try_into()?,
            f.result.0.try_into()?,
            f.body.context("missing body")?.0.try_into()?,
            count,
            width,
        ]);
        for l in &f.locals {
            out.push(l.ty.0.try_into()?);
        }
        for offset in &self.offsets {
            out.extend_from_slice(&offset.to_le_bytes()[..width as usize]);
        }
        out.extend_from_slice(&self.code);
        Ok(())
    }
}

fn put(buf: &mut [u8], pos: usize, n: usize) -> Result<()> {
    buf[pos..pos + 4].copy_from_slice(&u32::try_from(n)?.to_le_bytes());
    Ok(())
}

pub fn image(p: &Program) -> Result<Vec<u8>> {
    ensure!(
        p.target == Some(Target::LITTLE_64)
            && p.statics.is_empty()
            && p.structs.is_empty()
            && p.enums.is_empty()
            && p.type_exports.is_empty(),
        "unsupported program"
    );
    let n = p.functions.len();
    let mut out = vec![0; 16 + 4 * (n + 1)];
    out[..4].copy_from_slice(b"PIR1");
    put(&mut out, 4, n)?;
    put(&mut out, 8, p.types.len())?;
    for t in &p.types {
        out.push(index(&TYPES, t)?);
    }
    let base = out.len();
    let mut enc = Encoder::default();
    for (i, f) in p.functions.iter().enumerate() {
        enc.append(f, &mut out)?;
        let size = out.len() - base;
        put(&mut out, 20 + 4 * i, size)?;
    }
    let size = out.len() - base;
    put(&mut out, 12, size)?;
    Ok(out)
}

fn string(s: &str, b: &mut Vec<u8>) -> Result<()> {
    var(s.len().try_into()?, b);
    b.extend_from_slice(s.as_bytes());
    Ok(())
}

pub fn names(p: &Program) -> Result<Vec<u8>> {
    let mut pool = HashMap::new();
    let mut out = vec![0; 4];
    let mut names = vec![0; 4 * (1 + p.functions.len())];
    let base = names.len();
    for (i, f) in p.functions.iter().enumerate() {
        string(&f.name, &mut names)?;
        for local in &f.locals {
            let id = u32::try_from(pool.len())?;
            let next = pool.entry(&local.name);
            if let std::collections::hash_map::Entry::Vacant(_) = &next {
                string(&local.name, &mut out)?;
            }
            var(*next.or_insert(id), &mut names);
        }
        let size = names.len() - base;
        put(&mut names, 4 * (i + 1), size)?;
    }
    put(&mut out, 0, pool.len())?;
    out.extend(names);
    Ok(out)
}
