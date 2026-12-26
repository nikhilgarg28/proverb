//! `cargo xtask diff-instructions`: the contracts of `foundation::arch`
//! against a CPU (`trusted.instructions`).
//!
//! Each instruction is assembled with registers, constants and memory as its
//! operands, in every way that its `needs` allow, and runs on numbers near the
//! ends of each width and on random ones. The contract is computed from the
//! source for what went in and came out. An instruction is wrong if
//!
//! - its `gives` are false, or say something of a register that is `Unset`,
//! - it changes a register, a flag or memory that its signature does not name,
//! - it faults, or the assembler has no encoding for it.
//!
//! What a contract does not say is not noticed.

mod contract;
mod x86_64;

use contract::{Contracts, Scope, Source, Value};
use proverb_syntax::{Kind, Node};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// General registers and flags, in the order of the architecture's lists, and
/// what is in memory at the two operands there.
#[derive(Debug, Clone, PartialEq, Eq)]
struct State {
    registers: Vec<u64>,
    flags: Vec<bool>,
    memory: [[u64; 2]; 2],
    /// Whether a jump went to its label.
    taken: bool,
}

/// What an instruction reads or writes by a name of its signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    Register(usize),
    Flag(usize),
    /// One of the two operands in memory.
    Memory(usize),
    Constant(u64),
    /// `[base + index * 4 + 24]`
    Address(usize, usize),
    Label,
}

/// A name in the signature of an instruction.
struct Name<'a> {
    name: &'a str,
    ty: &'a str,
    /// Of its type, where it is a number: how many bits.
    bits: u32,
    written: bool,
    /// The one register or flag that its type is, if it is an entry of the
    /// `needs`.
    fixed: Option<Place>,
}

struct Instruction<'a> {
    name: &'a str,
    text: String,
    operands: Vec<Name<'a>>,
    entries: Vec<Name<'a>>,
    features: Vec<&'a str>,
    needs: Vec<Node<'a>>,
    gives: Vec<Node<'a>>,
    result: Option<&'a str>,
}

/// An instruction with its operands chosen.
struct Form<'a> {
    of: usize,
    places: BTreeMap<&'a str, Place>,
    line: String,
}

/// Random numbers, the same in each run (splitmix64).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// Often a number at which something changes: small, or near a power of 2.
    fn number(&mut self) -> u64 {
        let near = 1u64 << self.below(64);
        match self.below(8) {
            0 => self.next() % 4,
            1 => near,
            2 => near - 1,
            3 => near.wrapping_neg(),
            4 => 1 << [7, 8, 15, 16, 31, 32, 63][self.below(7)],
            5 => u64::MAX - self.next() % 4,
            _ => self.next() >> self.below(64),
        }
    }
}

const FORMS: usize = 40;
const RUNS: usize = 150;

pub fn compare(root: &Path, seed: u64) -> bool {
    let path = root.join("foundation/arch");
    let read = |name: &str| {
        let text = std::fs::read_to_string(path.join(name)).map_err(|e| e.to_string())?;
        Source::new(text)
    };
    let sources = (read("mod.prvb"), read("x86_64.prvb"));
    let found = match sources {
        (Ok(shared), Ok(arch)) => test(&shared, &arch, seed),
        (Err(e), _) | (_, Err(e)) => Err(e),
    };
    match found {
        Ok(report) => {
            for wrong in &report.wrong {
                eprintln!("error: {wrong}");
            }
            for left_out in &report.left_out {
                println!("left out: {left_out}");
            }
            println!(
                "x86_64: {} instructions in {} forms, {} runs on this CPU, {} wrong",
                report.instructions,
                report.forms,
                report.runs,
                report.wrong.len()
            );
            report.wrong.is_empty()
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

#[derive(Default)]
struct Report {
    instructions: usize,
    forms: usize,
    runs: usize,
    left_out: Vec<String>,
    /// One for each instruction that is wrong.
    wrong: Vec<String>,
}

fn test(shared: &Source, arch: &Source, seed: u64) -> Result<Report, String> {
    let contracts = Contracts::new(&[shared, arch]);
    let text = &arch.text[..];
    let mut report = Report::default();
    let mut random = Random(seed);
    let mut instructions = vec![];
    for (name, f) in arch.functions() {
        let Some(i) = instruction(text, name, f)? else {
            continue;
        };
        match i.features.iter().find(|f| !x86_64::has(f)) {
            Some(feature) => {
                let why = format!("`{name}`, since this CPU has no {feature}");
                report.left_out.push(why);
            }
            None => instructions.push(i),
        }
    }
    report.instructions = instructions.len();
    let mut forms = vec![];
    for (of, i) in instructions.iter().enumerate() {
        let before = forms.len();
        for _ in 0..FORMS {
            if let Some(places) = places(&contracts, text, i, &mut random)? {
                let line = x86_64::line(i, &places)?;
                if !forms[before..].iter().any(|f: &Form| f.line == line) {
                    forms.push(Form { of, places, line });
                }
            }
        }
        if forms.len() == before {
            report.wrong.push(format!("`{}` has no form", i.name));
        }
    }
    report.forms = forms.len();

    let mut runs = vec![];
    for (n, form) in forms.iter().enumerate() {
        let i = &instructions[form.of];
        let mut kept = 0;
        // most inputs of an instruction whose `needs` ask much are refused
        for _ in 0..RUNS * 20 {
            let state = state(&mut random);
            let unset = random.below(4) == 0;
            let scope = scope(i, form, &state, None, unset);
            if holds(&contracts, text, &i.needs, &scope)?.is_none() {
                runs.push((n, state, unset));
                kept += 1;
            }
            if kept == RUNS {
                break;
            }
        }
        if kept == 0 {
            report
                .wrong
                .push(format!("no input meets the `needs` of `{}`", i.name));
        }
    }
    report.runs = runs.len();
    let lines: Vec<&str> = forms.iter().map(|f| &f.line[..]).collect();
    let inputs: Vec<_> = runs.iter().map(|(n, s, _)| (*n, s)).collect();
    let outputs = match run(&lines, &inputs)? {
        Ok(outputs) => outputs,
        Err(refused) => {
            let says = |(n, why): (usize, String)| format!("`{}`: {why}", forms[n].line);
            report.wrong.extend(refused.into_iter().map(says));
            return Ok(report);
        }
    };
    let mut wrong: BTreeMap<usize, String> = BTreeMap::new();
    for ((n, before, unset), after) in runs.iter().zip(&outputs) {
        let form = &forms[*n];
        let i = &instructions[form.of];
        if wrong.contains_key(&form.of) {
            continue;
        }
        let scope = scope(i, form, before, Some(after), *unset);
        let false_one = holds(&contracts, text, &i.gives, &scope)?;
        let why = match (false_one, undeclared(i, form, before, after)) {
            (Some(e), _) => format!("`{}` is false", e.text(text)),
            (None, Some(changed)) => format!("it changes {changed}, which it does not name"),
            (None, None) => continue,
        };
        let shown = |names: &BTreeMap<&str, Value>| {
            let shown = names.iter().map(|(name, v)| format!("{name} = {v}"));
            shown.collect::<Vec<_>>().join(", ")
        };
        let (from, to) = (shown(&scope.before), shown(&scope.after));
        let line = &form.line;
        wrong.insert(
            form.of,
            format!("`{line}`: {why}\n  before: {from}\n  after: {to}"),
        );
    }
    report.wrong.extend(wrong.into_values());
    Ok(report)
}

/// The first of `conditions` that is false.
fn holds<'a>(
    contracts: &Contracts<'a>,
    text: &'a str,
    conditions: &[Node<'a>],
    scope: &Scope<'a>,
) -> Result<Option<Node<'a>>, String> {
    for e in conditions {
        match contracts.value(text, *e, scope) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some(*e)),
            Ok(v) => return Err(format!("`{}` is {v}", e.text(text))),
            Err(why) => return Err(format!("`{}`: {why}", e.text(text))),
        }
    }
    Ok(None)
}

/// The declaration `f`, if it is an instruction.
fn instruction<'a>(
    text: &'a str,
    name: &'a str,
    f: Node<'a>,
) -> Result<Option<Instruction<'a>>, String> {
    let attr = f.children().filter(|c| c.kind() == Kind::Attr);
    let marked = attr.filter_map(|a| {
        let word = a.child(Kind::Ident)?.text(text);
        (word == "instruction")
            .then(|| a.child(Kind::Str))
            .flatten()
    });
    let Some(line) = marked.map(|s| s.text(text)).next() else {
        return Ok(None);
    };
    let ident = |n: Node<'a>| n.child(Kind::Ident).map(|n| n.text(text));
    let named = |n: Node<'a>| {
        let ty = n.children().filter(|c| !c.is_token()).last()?;
        let written = ty.kind() == Kind::RefType && ty.child(Kind::Mut).is_some();
        let whole = match ty.kind() {
            Kind::RefType => ty.children().filter(|c| !c.is_token()).last()?,
            _ => ty,
        };
        let ty = whole.text(text);
        let number = ty.trim_start_matches("Mem<").trim_end_matches('>');
        let bits = number.strip_prefix(['u', 'i']).and_then(|n| n.parse().ok());
        Some(Name {
            name: ident(n)?,
            ty,
            bits: bits.unwrap_or(64),
            written,
            fixed: x86_64::place(ty),
        })
    };
    let params = f.child(Kind::Params).into_iter().flat_map(Node::children);
    let params = params.filter(|p| p.kind() == Kind::Param);
    let mut i = Instruction {
        name,
        text: line.trim_matches('"').to_string(),
        operands: params.filter_map(named).collect(),
        entries: vec![],
        features: vec![],
        needs: vec![],
        gives: vec![],
        result: None,
    };
    let items = |kind| {
        let list = f.child(kind).into_iter().flat_map(Node::children);
        list.filter(|c| c.kind() == Kind::ContractItem)
    };
    let proof = |item: Node<'a>| {
        let ty = item.child(Kind::ProofType)?;
        ty.children().find(|c| !c.is_token())
    };
    for item in items(Kind::Needs) {
        match proof(item) {
            None => i
                .entries
                .push(named(item).ok_or("an entry has a name and a type")?),
            Some(p) if p.kind() == Kind::PathType => {
                let said = p.text(text);
                let feature = said.strip_prefix("Has(").and_then(|f| f.strip_suffix(')'));
                i.features
                    .push(feature.ok_or_else(|| format!("`@{said}`"))?);
            }
            Some(p) => i.needs.push(p),
        }
    }
    i.gives = items(Kind::Gives).filter_map(proof).collect();
    let result = f.child(Kind::Ret).and_then(|r| r.child(Kind::NamedRet));
    i.result = result.and_then(|r| r.child(Kind::Param)).and_then(ident);
    Ok(Some(i))
}

/// Operands for `i`, unless its `needs` refuse those that were chosen.
fn places<'a>(
    contracts: &Contracts<'a>,
    text: &'a str,
    i: &Instruction<'a>,
    random: &mut Random,
) -> Result<Option<BTreeMap<&'a str, Place>>, String> {
    let fixed = i.entries.iter().filter_map(|e| Some((e.name, e.fixed?)));
    let mut places: BTreeMap<&str, Place> = fixed.collect();
    if places.len() != i.entries.len() {
        return Err(format!(
            "an entry of `{}` has a type that is not known",
            i.name
        ));
    }
    // two that are written are never one register
    let mut used: Vec<Place> = i.entries.iter().filter_map(|e| e.fixed).collect();
    let mut memory = 0;
    for p in &i.operands {
        let any = |random: &mut Random| random.below(x86_64::REGISTERS.len());
        let place = match p.ty {
            "Label" => Place::Label,
            "Address" => Place::Address(any(random), any(random)),
            ty if ty.starts_with("Mem<") => Place::Memory(0),
            _ if p.written => Place::Register(any(random)),
            _ => match random.below(3) {
                0 => Place::Register(any(random)),
                1 => Place::Memory(1),
                _ => Place::Constant(random.number() & (u64::MAX >> (64 - p.bits))),
            },
        };
        memory += matches!(place, Place::Memory(1)) as usize;
        if p.written && used.contains(&place) {
            return Ok(None);
        }
        if p.written {
            used.push(place);
        }
        places.insert(p.name, place);
    }
    if memory > 1 {
        return Ok(None);
    }
    let scope = Scope {
        operands: operands(&places),
        ..Scope::default()
    };
    for e in &i.needs {
        // the ones that speak of more than the form are for each run
        if e.text(text).contains("operand!")
            && contracts.value(text, *e, &scope) == Ok(Value::Bool(false))
        {
            return Ok(None);
        }
    }
    Ok(Some(places))
}

/// `operand!(x)` for each operand.
fn operands<'a>(places: &BTreeMap<&'a str, Place>) -> BTreeMap<&'a str, Value> {
    let form = |p: &Place| {
        let (name, n) = match *p {
            Place::Register(r) => ("Register", x86_64::number(r)),
            Place::Memory(m) => ("Memory", 64 * (1 + m as u64)),
            Place::Constant(c) => ("Constant", c),
            _ => return None,
        };
        Some(Value::Made(name.to_string(), vec![Value::number(n.into())]))
    };
    places
        .iter()
        .filter_map(|(x, p)| Some((*x, form(p)?)))
        .collect()
}

fn state(random: &mut Random) -> State {
    // equal numbers matter to a comparison
    let few = [random.number(), random.number(), random.number()];
    let mut number = || match random.below(3) {
        0 => few[random.below(3)],
        _ => random.number(),
    };
    State {
        registers: x86_64::REGISTERS.iter().map(|_| number()).collect(),
        memory: [[number(), number()], [number(), number()]],
        flags: x86_64::FLAGS.iter().map(|_| random.below(2) == 0).collect(),
        taken: false,
    }
}

/// What the names of `i` hold before it, and after it once it has run. With
/// `unset`, what it writes held nothing before.
fn scope<'a>(
    i: &Instruction<'a>,
    form: &Form<'a>,
    before: &State,
    after: Option<&State>,
    unset: bool,
) -> Scope<'a> {
    let mut scope = Scope {
        operands: operands(&form.places),
        ..Scope::default()
    };
    for (names, entry) in [(&i.operands, false), (&i.entries, true)] {
        for x in names {
            let place = form.places[x.name];
            let held = |s: &State| {
                let low = |n: u64| Value::number((n & (u64::MAX >> (64 - x.bits))).into());
                let v = match place {
                    Place::Register(r) => low(s.registers[r]),
                    Place::Flag(f) => Value::Bool(s.flags[f]),
                    Place::Memory(m) => low(s.memory[m][0]),
                    Place::Constant(c) => low(c),
                    Place::Address(base, index) => {
                        let index = s.registers[index].wrapping_mul(4);
                        low(s.registers[base].wrapping_add(index).wrapping_add(24))
                    }
                    Place::Label => return Value::unset(),
                };
                if x.written || entry { Value::set(v) } else { v }
            };
            let first = match unset && x.written {
                true => Value::unset(),
                false => held(before),
            };
            scope.before.insert(x.name, first);
            if let Some(after) = after.filter(|_| x.written) {
                scope.after.insert(x.name, held(after));
            }
        }
    }
    if let (Some(after), Some(r)) = (after, i.result) {
        scope.before.insert(r, Value::Bool(after.taken));
    }
    scope
}

/// Something that `form` changed and has no name for.
fn undeclared(i: &Instruction, form: &Form, before: &State, after: &State) -> Option<String> {
    let names = i.operands.iter().chain(&i.entries).filter(|x| x.written);
    let written: Vec<_> = names.map(|x| (form.places[x.name], x.bits)).collect();
    let mut expected = after.clone();
    expected.taken = false;
    for &(place, bits) in &written {
        match place {
            Place::Register(r) => expected.registers[r] = before.registers[r],
            Place::Flag(f) => expected.flags[f] = before.flags[f],
            Place::Memory(m) => {
                let kept = u64::MAX.checked_shl(bits).unwrap_or(0);
                expected.memory[m][0] = expected.memory[m][0] & kept | before.memory[m][0] & !kept;
            }
            _ => {}
        }
    }
    let differs = |a: &[u64], b: &[u64]| a.iter().zip(b).position(|(a, b)| a != b);
    if let Some(r) = differs(&expected.registers, &before.registers) {
        return Some(format!("`{}`", x86_64::REGISTERS[r]));
    }
    if expected.flags != before.flags {
        return Some("a flag".to_string());
    }
    (expected.memory != before.memory).then(|| "memory".to_string())
}

/// The lines that the assembler refuses, each with its reason.
type Refused = Vec<(usize, String)>;

/// Runs line `n` on a state for each `(n, state)`.
fn run(lines: &[&str], inputs: &[(usize, &State)]) -> Result<Result<Vec<State>, Refused>, String> {
    static RUN: AtomicUsize = AtomicUsize::new(0);
    let (process, n) = (std::process::id(), RUN.fetch_add(1, Ordering::Relaxed));
    let dir = std::env::temp_dir().join(format!("proverb-instructions-{process}-{n}"));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let out = run_in(&dir, lines, inputs);
    // only what this run wrote is in the directory
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn run_in(
    dir: &Path,
    lines: &[&str],
    inputs: &[(usize, &State)],
) -> Result<Result<Vec<State>, Refused>, String> {
    let io = |e: std::io::Error| e.to_string();
    let (assembly, first) = x86_64::program(lines);
    std::fs::write(dir.join("lines.s"), assembly).map_err(io)?;
    std::fs::write(dir.join("main.c"), x86_64::MAIN).map_err(io)?;
    let made = Command::new("clang")
        .args(["-O1", "-o", "run", "main.c", "lines.s"])
        .current_dir(dir)
        .output()
        .map_err(|e| format!("cannot run clang: {e}"))?;
    if !made.status.success() {
        let says = String::from_utf8_lossy(&made.stderr).into_owned();
        let refused = says.lines().filter_map(|l| {
            let (line, why) = l.strip_prefix("lines.s:")?.split_once(": error: ")?;
            let line: usize = line.split(':').next()?.parse().ok()?;
            Some((line.checked_sub(first)?, why.to_string()))
        });
        let refused: Refused = refused.filter(|(n, _)| *n < lines.len()).collect();
        return match refused.is_empty() {
            true => Err(says),
            false => Ok(Err(refused)),
        };
    }
    let mut words = vec![];
    for (n, s) in inputs {
        words.push(*n as u64);
        words.extend(x86_64::words(s));
    }
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut child = Command::new(dir.join("run"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(io)?;
    let mut stdin = child.stdin.take().ok_or("no input")?;
    let writer = std::thread::spawn(move || stdin.write_all(&bytes));
    let out = child.wait_with_output().map_err(io)?;
    // a program that stopped early has closed its input
    let _ = writer.join();
    let words = out.stdout.chunks_exact(8);
    let words = words.map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes")));
    let words: Vec<u64> = words.collect();
    let outputs: Vec<State> = words
        .chunks_exact(x86_64::WORDS)
        .map(x86_64::state)
        .collect();
    if outputs.len() < inputs.len() {
        let (n, s) = inputs[outputs.len()];
        return Err(format!("`{}` faults ({}) on {s:?}", lines[n], out.status));
    }
    Ok(Ok(outputs))
}

#[cfg(all(test, target_arch = "x86_64", target_os = "linux"))]
mod tests {
    use super::{Source, test};

    /// What the comparison says of an instruction, with what a contract has
    /// around it.
    fn wrong(declaration: &str) -> Vec<String> {
        let shared = "pub logic fn num(b: bool) -> Nat { if b { 1 } else { 0 } }
            pub logic fn no_memory(o: Operand) -> Prop {
                match o { Operand::Memory(_) => false, _ => true }
            }";
        let source = |text: &str| Source::new(text.to_string()).expect("it parses");
        let report = test(&source(shared), &source(declaration), 1);
        report.expect("it runs").wrong
    }

    const FLAGS: &str =
        "c: &mut Carry, z: &mut Zero, g: &mut Sign, o: &mut Overflow, p: &mut Parity";

    fn sub(flags: &str, needs: &str, gives: &str) -> Vec<String> {
        wrong(&format!(
            "#[instruction(\"sub {{d:32}}, {{s}}\")]
            pub trusted \"SDM\" fn sub32<D: General>(d: &mut Gpr<D>, s: u32)
                needs({flags}, @(matches!(d, Gpr::Set(_))){needs})
                gives({gives});"
        ))
    }

    const RIGHT: &str = "@(final!(d).get() + s === d.u32() + num(final!(c).get()) * 4294967296)";

    #[test]
    fn a_right_contract_passes() {
        assert_eq!(sub(FLAGS, "", RIGHT), Vec::<String>::new());
    }

    #[test]
    fn mistakes_are_noticed() {
        let one = |found: Vec<String>, says: &str| {
            assert!(found.iter().any(|f| f.contains(says)), "{says}: {found:?}");
        };
        // the upper half is not kept
        let upper = RIGHT.replace("d.u32()", "d.get()");
        one(sub(FLAGS, "", &upper), "is false");
        // the borrow, only where there is one
        one(
            sub(FLAGS, "", "@(final!(d).get() + s === d.u32())"),
            "is false",
        );
        // wrong for one number only
        one(
            sub(FLAGS, "", "@(final!(d).get() < 4294967295)"),
            "is false",
        );
        let four = FLAGS.replace(", p: &mut Parity", "");
        one(sub(&four, "", RIGHT), "changes a flag");
        // no encoding takes two operands in memory
        let mov = "#[instruction(\"mov {d}, {s}\")]
            pub trusted \"SDM\" fn mov(d: &mut Mem<u32>, s: u32) needs(NEEDS)
            gives(@(final!(d) === Mem::Set(s)));";
        one(wrong(&mov.replace("NEEDS", "")), "");
        let fits = mov.replace("NEEDS", "@(unfold!(no_memory(operand!(s))))");
        assert_eq!(wrong(&fits), Vec::<String>::new());
    }
}
