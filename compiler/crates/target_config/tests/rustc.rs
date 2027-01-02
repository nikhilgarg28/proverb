//! Compares the layout of random types with what rustc gives them
//! (`layout.enum`, `layout.enum.spare`): size, alignment, where each field is,
//! and the number that says which variant a value is.
//!
//! Fields lie in the order that rustc gives them (`layout.order`). Tuples are
//! left out: rustc keeps the last part of one last.

use proverb_target::ScalarAlign;
use proverb_target::layout::{Layout, Rule, Tag, as_declared, place};
use std::fmt::Write;
use std::process::Command;

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

/// A type: its Rust name, a value of it if it has one, and its layout here.
#[derive(Clone)]
struct Made {
    name: String,
    value: Option<String>,
    layout: Layout,
}

struct Types {
    random: Random,
    rule: Rule,
    source: String,
    checks: String,
    count: usize,
}

impl Types {
    fn scalar(&mut self) -> Made {
        let r = self.rule;
        let (name, value, layout) = match self.random.below(13) {
            0 | 1 => ("bool", Some("true"), r.bool()),
            2 | 3 => ("char", Some("'x'"), r.char()),
            4 => ("u8", Some("7u8"), r.int(8)),
            5 => ("u16", Some("7u16"), r.int(16)),
            6 => ("u32", Some("7u32"), r.int(32)),
            7 => ("u64", Some("7u64"), r.int(64)),
            8 => ("u128", Some("7u128"), r.int(128)),
            9 => ("&'static u8", Some("&7u8"), r.pointer()),
            10 => ("&'static str", Some("\"text\""), r.slice()),
            11 => ("()", Some("()"), Layout::ZERO),
            _ => ("Never", None, Layout::NEVER),
        };
        Made {
            name: name.into(),
            value: value.map(Into::into),
            layout,
        }
    }

    fn make(&mut self, depth: u32) -> Made {
        match self.random.below(8) {
            _ if depth == 0 => self.scalar(),
            0 | 1 => self.scalar(),
            2 => {
                let of = self.make(depth - 1);
                let n = [1, 2, 3, 7][self.random.below(4) as usize];
                Made {
                    name: format!("[{}; {n}]", of.name),
                    value: of.value.map(|v| format!("[{}]", vec![v; n].join(", "))),
                    layout: self.rule.array(of.layout, n as u64),
                }
            }
            3 | 4 => self.record(depth),
            _ => self.choice(depth),
        }
    }

    fn record(&mut self, depth: u32) -> Made {
        let fields: Vec<_> = (0..1 + self.random.below(4))
            .map(|_| self.make(depth - 1))
            .collect();
        let align = [1, 1, 1, 1, 1, 2, 8, 64][self.random.below(8) as usize];
        let fixed = self.random.below(4) == 0;
        let layouts: Vec<_> = fields.iter().map(|f| f.layout).collect();
        let layout = match fixed {
            true => self.rule.fixed(&layouts, Some(align)),
            false => self.rule.product(&layouts, Some(align)),
        };
        // an alignment leaves a struct without bytes alone, which Rust does not
        if layout.count == 0 {
            return self.scalar();
        }
        self.count += 1;
        let name = format!("T{}", self.count);
        let types: Vec<_> = fields.iter().map(|f| f.name.as_str()).collect();
        let repr = match (fixed, align) {
            (true, n) => format!("#[repr(C, align({n}))]"),
            (false, 1) => String::new(),
            (false, n) => format!("#[repr(align({n}))]"),
        };
        let types = types.join(", ");
        writeln!(
            self.source,
            "#[derive(Clone, Copy)] {repr} struct {name}({types});"
        )
        .unwrap();
        let (_, at) = match fixed {
            true => as_declared(&layouts, align.ilog2()),
            false => place(&layouts, 0, align.ilog2()),
        };
        let values: Option<Vec<_>> = fields.iter().map(|f| f.value.clone()).collect();
        let value = values.map(|v| format!("{name}({})", v.join(", ")));
        if let Some(value) = &value {
            self.places(&name, value, &name, &layouts, &at);
        }
        Made {
            value,
            name,
            layout,
        }
    }

    /// Checks where each field with bytes lies in this value.
    fn places(&mut self, name: &str, value: &str, pattern: &str, fields: &[Layout], at: &[u128]) {
        let names: Vec<_> = (0..fields.len()).map(|i| format!("f{i}")).collect();
        write!(
            self.checks,
            "    {{ let v = {value}; if let {pattern}({}) = &v {{",
            names.join(", ")
        )
        .unwrap();
        for (i, _) in fields.iter().enumerate().filter(|(_, l)| l.count > 0) {
            write!(self.checks, " place(\"{name}.{i}\", &v, f{i}, {});", at[i]).unwrap();
        }
        writeln!(self.checks, " }} }}").unwrap();
    }

    fn choice(&mut self, depth: u32) -> Made {
        let mut variants: Vec<Vec<Made>> = (0..1 + self.random.below(5))
            .map(|_| {
                let fields = [0, 0, 1, 1, 2, 3][self.random.below(6) as usize];
                (0..fields).map(|_| self.make(depth - 1)).collect()
            })
            .collect();
        if self.random.below(40) == 0 {
            variants.extend(vec![vec![]; 300]);
        }
        self.count += 1;
        let name = format!("T{}", self.count);
        let declared = variants.iter().enumerate().map(|(i, v)| {
            let types: Vec<_> = v.iter().map(|f| f.name.as_str()).collect();
            match types[..] {
                [] => format!("V{i}"),
                _ => format!("V{i}({})", types.join(", ")),
            }
        });
        let declared = declared.collect::<Vec<_>>().join(", ");
        writeln!(
            self.source,
            "#[derive(Clone, Copy)] enum {name} {{ {declared} }}"
        )
        .unwrap();
        let layouts: Vec<_> = (variants.iter())
            .map(|v| v.iter().map(|v| v.layout).collect())
            .collect();
        let made = self.rule.r#enum(&layouts);

        let mut first = None;
        for (i, v) in variants.iter().enumerate() {
            let values: Option<Vec<_>> = v.iter().map(|f| f.value.clone()).collect();
            let value = match values {
                None => continue,
                Some(v) if v.is_empty() => format!("{name}::V{i}"),
                Some(v) => format!("{name}::V{i}({})", v.join(", ")),
            };
            let number = match made.tag {
                Tag::Stored { bytes } => Some((0, bytes, i as u128)),
                Tag::Spare {
                    at,
                    bytes,
                    held,
                    from,
                    first,
                } if held != i => {
                    let max = u128::MAX >> (128 - 8 * bytes);
                    let number = first.wrapping_add((i - from) as u128) & max;
                    Some((at, bytes, number))
                }
                _ => None,
            };
            if let Some((at, bytes, number)) = number {
                writeln!(
                    self.checks,
                    "    number(\"{name}::V{i}\", {value}, {at}, {bytes}, {number});"
                )
                .unwrap();
            }
            if !v.is_empty() {
                let variant = format!("{name}::V{i}");
                self.places(&variant, &value, &variant, &layouts[i], &made.fields[i]);
            }
            first.get_or_insert(value);
        }
        Made {
            name,
            value: first,
            layout: made.layout,
        }
    }
}

const CHECKS: &str = r#"
use std::cell::Cell;
thread_local!(static WRONG: Cell<u32> = const { Cell::new(0) });
fn same(what: &str, name: &str, here: u128, rustc: u128) {
    if here != rustc {
        WRONG.set(WRONG.get() + 1);
        println!("{what} of {name}: {here} here, {rustc} in rustc");
    }
}
fn whole<T>(name: &str, size: u128, align: u128) {
    same("size", name, size, size_of::<T>() as u128);
    same("alignment", name, align, align_of::<T>() as u128);
}
fn place<T, F>(name: &str, v: &T, f: &F, at: usize) {
    let found = std::ptr::from_ref(f) as usize - std::ptr::from_ref(v) as usize;
    same("field", name, at as u128, found as u128);
}
#[inline(never)]
fn number<T>(name: &str, v: T, at: usize, bytes: usize, number: u128) {
    let mut found = [0; 16];
    let from = std::ptr::from_ref(&v).cast::<u8>();
    for i in 0..bytes {
        found[i] = unsafe { from.add(at + i).read() };
    }
    same("number", name, number, u128::from_le_bytes(found));
}
"#;

#[test]
#[cfg(target_endian = "little")]
fn random_types_lie_as_in_rust() {
    let seed = match std::env::var("PROVERB_LAYOUT_SEED") {
        Ok(seed) => seed.parse().unwrap(),
        Err(_) => 0x9e37_79b9_7f4a_7c15,
    };
    let mut t = Types {
        random: Random(seed),
        rule: Rule {
            pointer_bits: usize::BITS,
            scalars: ScalarAlign {
                u64: align_of::<u64>() as u32,
                u128: align_of::<u128>() as u32,
                f64: align_of::<f64>() as u32,
            },
        },
        source: "#![allow(warnings)]\n#[derive(Clone, Copy)] enum Never {}\n".into(),
        checks: String::new(),
        count: 0,
    };
    let (mut source, count) = (String::new(), 2500);
    for _ in 0..count {
        let Made { name, layout, .. } = t.make(3);
        let (size, align) = (layout.size(), layout.align());
        writeln!(t.checks, "    whole::<{name}>({name:?}, {size}, {align});").unwrap();
    }
    source.push_str(&t.source);
    source.push_str(CHECKS);
    // rustc is slow on one large function
    let lines: Vec<_> = t.checks.lines().collect();
    for (i, part) in lines.chunks(200).enumerate() {
        writeln!(source, "fn part{i}() {{\n{}\n}}", part.join("\n")).unwrap();
    }
    source.push_str("fn main() {\n");
    for i in 0..lines.len().div_ceil(200) {
        writeln!(source, "    part{i}();").unwrap();
    }
    source.push_str("    std::process::exit((WRONG.get() > 0) as i32);\n}\n");

    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let (file, program) = (dir.join("layouts.rs"), dir.join("layouts"));
    std::fs::write(&file, source).unwrap();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let built = Command::new(rustc)
        .args(["--edition", "2024", "-o"])
        .args([&program, &file])
        .status()
        .unwrap();
    assert!(built.success());
    let run = Command::new(&program).output().unwrap();
    let out = String::from_utf8_lossy(&run.stdout);
    let first: Vec<_> = out.lines().take(20).collect();
    assert!(run.status.success(), "{}", first.join("\n"));
}
