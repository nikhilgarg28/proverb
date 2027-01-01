//! An independent decoder for bytes.value. Share declarations and input
//! bytes with the Lean model, never a validity result computed by the
//! compiler. Run with PROVERB_BYTE_ORACLE=1 after building ByteScalars.
#[path = "common/workspace.rs"]
mod workspace;
use std::fmt::Write;
use std::io::Write as _;
use std::process::{Command, Stdio};

#[derive(Clone, Copy)]
enum Kind {
    Bits,
    Bool,
    Char(bool),
    Text,
    Array(usize, usize),
    Slice(usize),
    Pair(usize, usize, usize),
    Tagged(u8, usize, u8, usize, usize),
    Empty,
}

#[derive(Clone, Copy)]
struct Type {
    size: usize,
    align: usize,
    kind: Kind,
}

const LIMIT: usize = 15;
// Include nested variants, padding on both sides of a field, empty
// guards, arrays of enums and an empty array of an aligned record.
const SAMPLE: usize = 36;

impl Type {
    fn accepts(self, types: &[Type], b: &[u8]) -> bool {
        let at = |i: usize, off: usize| {
            let t = types[i];
            t.accepts(types, &b[off..off + t.size])
        };
        match self.kind {
            Kind::Text => b.len() <= LIMIT && std::str::from_utf8(b).is_ok(),
            Kind::Slice(i) => {
                let t = types[i];
                t.size > 0
                    && b.len().is_multiple_of(t.size)
                    && b.len() / t.size <= LIMIT
                    && b.chunks(t.size).all(|part| t.accepts(types, part))
            }
            _ if b.len() != self.size => false,
            Kind::Bits => true,
            Kind::Bool => matches!(b, [0 | 1]),
            Kind::Char(be) => {
                let bytes = b.try_into().unwrap();
                char::from_u32(if be {
                    u32::from_be_bytes(bytes)
                } else {
                    u32::from_le_bytes(bytes)
                })
                .is_some()
            }
            // A false proof field has no representation, even at size zero.
            Kind::Empty => false,
            Kind::Array(i, n) => (0..n).all(|k| at(i, k * types[i].size)),
            Kind::Pair(i, j, off) => at(i, 0) && at(j, off),
            Kind::Tagged(t, i, u, j, off) => match b[0] {
                k if k == t => at(i, off),
                k if k == u => at(j, off),
                _ => false,
            },
        }
    }

    fn describe(self, types: &[Type]) -> String {
        let n = self.size;
        match self.kind {
            Kind::Bits => format!("0 {n}"),
            Kind::Bool => "1".into(),
            Kind::Char(be) => format!("2 {}", u8::from(be)),
            Kind::Text => format!("3 {LIMIT}"),
            Kind::Array(i, k) => format!("4 {} {k} {i}", types[i].size),
            Kind::Slice(i) => format!("5 {} {LIMIT} {i}", types[i].size),
            Kind::Pair(i, j, off) => {
                format!("6 {n} {i} 0 {} {j} {off} {}", types[i].size, types[j].size)
            }
            Kind::Tagged(t, i, u, j, off) => {
                format!(
                    "7 {n} {off} {t} {i} {} {u} {j} {}",
                    types[i].size, types[j].size
                )
            }
            Kind::Empty => "8".into(),
        }
    }
}

#[derive(Default)]
struct Cases {
    types: Vec<Type>,
    sample: Vec<Vec<(Vec<u8>, bool)>>,
    rows: String,
    yes: usize,
    no: usize,
}

impl Cases {
    fn add(&mut self, size: usize, align: usize, kind: Kind) -> usize {
        let id = self.types.len();
        let t = Type { size, align, kind };
        writeln!(self.rows, "0 {}", t.describe(&self.types)).unwrap();
        self.types.push(t);
        if id < SAMPLE {
            self.sample.push(Vec::new());
        }
        id
    }

    fn read(&mut self, i: usize, bytes: &[u8]) -> bool {
        let ok = self.types[i].accepts(&self.types, bytes);
        if i < SAMPLE {
            self.sample[i].push((bytes.to_vec(), ok));
        }
        self.yes += usize::from(ok);
        self.no += usize::from(!ok);
        write!(self.rows, "1 {i} {}", u8::from(ok)).unwrap();
        for b in bytes {
            write!(self.rows, " {b}").unwrap();
        }
        self.rows.push('\n');
        ok
    }

    // Compile a bounded native sample of the same declarations and
    // inputs. The other byte order and the model's deliberately small
    // usize limit are tested only between the two interpreters.
    fn program(&self) -> (String, usize) {
        let mut src = String::from("use foundation::mem::TryFromBytes;\n");
        let mut main = String::from("fn main() -> u32 {\n");
        let mut names = Vec::<String>::new();
        let mut count = 0;
        let mut records = 0;
        let mut enums = 0;
        let mut arrays = 0;
        for (id, ty) in self.types.iter().enumerate().take(SAMPLE) {
            let name = format!("Case{id}");
            let mut declare = |repr, item: String| {
                writeln!(src, "#[repr({repr})]\n#[derive(TryFromBytes)]\n{item}").unwrap();
                name.clone()
            };
            let t = match ty.kind {
                Kind::Bits if ty.size == 0 => "()".into(),
                Kind::Bits => format!("u{}", ty.size * 8),
                Kind::Bool => "bool".into(),
                Kind::Char(cfg!(target_endian = "big")) => "char".into(),
                Kind::Text => "str".into(),
                Kind::Empty => declare(
                    "C",
                    format!("struct {name} {{ #[check(false)] h: @(1 === 2) }}"),
                ),
                Kind::Array(i, n) if !names[i].is_empty() => {
                    arrays += 1;
                    format!("[{}; {n}]", names[i])
                }
                Kind::Slice(i) if !names[i].is_empty() => format!("[{}]", names[i]),
                Kind::Pair(i, j, _) if !names[i].is_empty() && !names[j].is_empty() => {
                    records += 1;
                    declare(
                        "C",
                        format!("struct {name} {{ a: {}, b: {} }}", names[i], names[j]),
                    )
                }
                Kind::Tagged(t, i, u, j, _) if !names[i].is_empty() && !names[j].is_empty() => {
                    enums += 1;
                    declare(
                        "C, u8",
                        format!(
                            "enum {name} {{ A({}) = {t}, B({}) = {u} }}",
                            names[i], names[j]
                        ),
                    )
                }
                _ => String::new(),
            };
            if !t.is_empty() && !self.sample[id].is_empty() {
                writeln!(src, "fn read{id}() -> bool {{").unwrap();
                for (k, (b, ok)) in self.sample[id].iter().enumerate() {
                    if let Kind::Slice(i) = ty.kind
                        && b.len() > LIMIT * self.types[i].size
                    {
                        continue;
                    }
                    // Two invalid bytes suffice here. The other two
                    // implementations check all 256 possible bools.
                    if matches!(ty.kind, Kind::Bool) && !matches!(k, 0 | 1 | 2 | 255) {
                        continue;
                    }
                    let fail = if *ok { "!" } else { "" };
                    writeln!(src, "let b{k}: [u8; {}] = {b:?};", b.len()).unwrap();
                    writeln!(
                        src,
                        "if {fail}<{t} as TryFromBytes>::check(&b{k}[..]) {{ return false; }}"
                    )
                    .unwrap();
                    count += 1;
                }
                src.push_str("true\n}\n");
                writeln!(main, "if !read{id}() {{ return {}; }}", id + 1).unwrap();
            }
            names.push(t);
        }
        assert!(arrays > 0 && records > 1 && enums > 1);
        eprintln!("{records} records, {arrays} arrays, {enums} enums, {count} native reads");
        src.push_str(&main);
        src.push_str("0\n}\n");
        (src, count)
    }

    fn compare(&self) {
        let mut child = Command::new("lean")
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../lean"))
            .args(["--run", "ByteReaderOracle.lean"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let sent = child.stdin.take().unwrap().write_all(self.rows.as_bytes());
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        sent.unwrap();
        assert_eq!(
            String::from_utf8(out.stdout).unwrap().trim(),
            format!("{} types, {} reads", self.types.len(), self.yes + self.no)
        );
    }
}

#[test]
fn readers_agree_on_native_values_and_field_boundaries() {
    let mut cases = Cases::default();
    let unit = cases.add(0, 1, Kind::Bits);
    let forbidden = cases.add(0, 1, Kind::Empty);
    let flag = cases.add(1, 1, Kind::Bool);
    for b in 0..=255 {
        assert_eq!(cases.read(flag, &[b]), b < 2);
    }
    for be in [false, true] {
        let letter = cases.add(4, 4, Kind::Char(be));
        for n in [
            0u32,
            0xd7ff,
            0xd800,
            0xdfff,
            0xe000,
            0x10ffff,
            0x110000,
            u32::MAX,
        ] {
            let bytes = if be { n.to_be_bytes() } else { n.to_le_bytes() };
            cases.read(letter, &bytes);
        }
    }
    let byte = cases.add(1, 1, Kind::Bits);
    let word = cases.add(4, 4, Kind::Bits);
    let gap = cases.add(8, 4, Kind::Pair(flag, word, 4));
    assert!(cases.read(gap, &[1, 255, 255, 255, 0, 0, 0, 0]));
    let guarded = cases.add(1, 1, Kind::Tagged(7, forbidden, 251, unit, 1));
    assert!(!cases.read(guarded, &[7]));
    assert!(cases.read(guarded, &[251]));
    let fixed = cases.types.len();
    let text = cases.add(0, 1, Kind::Text);
    for b in [
        b"" as &[u8],
        "λ🚲".as_bytes(),
        &[0x80],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xe2, 0x82],
    ] {
        cases.read(text, b);
    }
    for i in [unit, forbidden, flag, byte, word, gap] {
        let slice = cases.add(0, 1, Kind::Slice(i));
        for n in 0..=(LIMIT + 1) * cases.types[i].size.max(1) {
            cases.read(slice, &vec![0; n]);
        }
    }
    let mut seed = 0x1110_f1ed_u32;
    let mut pick = |n| {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed as usize % n
    };
    let mut eligible: Vec<_> = (0..fixed).collect();
    for _ in 0..512 {
        let i = eligible[pick(eligible.len())];
        let j = eligible[pick(eligible.len())];
        let a = cases.types[i];
        let b = cases.types[j];
        let align = a.align.max(b.align);
        let id = match pick(3) {
            0 => {
                let count = pick(5);
                // Even an aligned element makes a zero-length array
                // of alignment one (types.zero-size).
                cases.add(
                    a.size * count,
                    if count == 0 { 1 } else { a.align },
                    Kind::Array(i, count),
                )
            }
            1 => {
                let off = a.size.next_multiple_of(b.align);
                let size = (off + b.size).next_multiple_of(align);
                cases.add(size, align, Kind::Pair(i, j, off))
            }
            _ => {
                let size = (align + a.size.max(b.size)).next_multiple_of(align);
                let tag = pick(256) as u8;
                cases.add(size, align, Kind::Tagged(tag, i, !tag, j, align))
            }
        };
        let t = cases.types[id];
        if t.size <= 32 {
            eligible.push(id);
        }
        let mut b = vec![0; t.size];
        cases.read(id, &b);
        if let Some(short) = b.get(1..) {
            assert!(!cases.read(id, short));
        }
        assert!(!cases.read(id, &vec![1; t.size + 1]));
        for k in 0..12 {
            for x in &mut b {
                *x = pick(256) as u8;
            }
            if let Kind::Tagged(left, _, right, _, _) = t.kind {
                b[0] = [left, right, b[0]][k % 3];
            }
            cases.read(id, &b);
        }
    }
    eprintln!(
        "{} types, {} accepted, {} rejected",
        cases.types.len(),
        cases.yes,
        cases.no
    );
    assert!(cases.yes >= 500 && cases.no >= 3000);

    if std::env::var_os("PROVERB_BYTE_ORACLE").is_some() {
        cases.compare();
        let (src, count) = cases.program();
        assert!(count >= 300);
        let w = workspace::Workspace::new();
        w.write("main.prvb", &src);
        let run = w.run(&["run", "--backend", "c", "main.prvb"]);
        assert!(
            run.status.success(),
            "reader mismatch, exit code is case index + 1: {:?}\n{}\n{src}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
