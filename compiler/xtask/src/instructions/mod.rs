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

mod aarch64;
mod contract;
mod riscv64;
mod x86_64;

use contract::{Contracts, Scope, Source, Value};
use proverb_syntax::{Kind, Node};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// What the comparison has to know of an architecture.
struct Arch {
    /// Of its module in `foundation::arch`.
    name: &'static str,
    registers: &'static [&'static str],
    /// The flags with their bits in the register that has them all.
    flags: &'static [(&'static str, u32)],
    /// What the other bits of that register are.
    other_flags: u64,
    /// The number that a register has in an encoding, from its place in the
    /// list.
    number: fn(usize) -> u64,
    /// Whether the CPU has a feature that the module names.
    has: fn(&str) -> bool,
    /// The name of the lowest bits of a register.
    part: fn(&str, u32) -> String,
    /// How a constant of so many bits is written.
    constant: fn(u64, u32) -> String,
    /// The text of one of the two operands in memory, of so many bits.
    memory: fn(usize, u32) -> String,
    /// That of the address `base + index * 4 + 24`, or of another one if no
    /// contract says something of it.
    address: fn(&str, &str) -> String,
    /// The assembly of a program for `run.c`, and the number of the line at
    /// which the first of these lines is. Each has a line of its own.
    program: fn(&[&str]) -> (String, usize),
    /// What clang has to be told to build for it.
    clang: &'static [&'static str],
    /// What runs a program of it on another CPU.
    emulator: Option<&'static str>,
}

const ARCHES: [Arch; 3] = [x86_64::ARCH, aarch64::ARCH, riscv64::ARCH];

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

impl State {
    /// What is in memory from byte `at` of an operand there.
    fn loaded(&self, operand: usize, at: u32) -> u64 {
        let [low, high] = self.memory[operand].map(u128::from);
        ((high << 64 | low) >> (8 * at)) as u64
    }

    /// The same memory, but for the `bits` from byte `at` of an operand, which
    /// are those of `other`.
    fn restore(&mut self, other: &State, operand: usize, at: u32, bits: u32) {
        let mask = (u128::MAX >> (128 - bits)) << (8 * at);
        for (n, word) in self.memory[operand].iter_mut().enumerate() {
            let mask = (mask >> (64 * n)) as u64;
            *word = *word & !mask | other.memory[operand][n] & mask;
        }
    }
}

/// What an instruction reads or writes by a name of its signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    Register(usize),
    Flag(usize),
    /// One of the two operands in memory.
    Memory(usize),
    /// The place so many bytes after the start of one of them.
    Neighbour(usize, u32),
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
    flow: Flow,
}

/// Where control goes after an instruction, by its signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Flow {
    /// It takes no label.
    On,
    /// It takes a label, and its result says whether it went there.
    Either,
    /// Its result is `!`.
    Label,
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
        match self.below(9) {
            0 => self.next() % 4,
            8 => self.next() % 64,
            1 => near,
            2 => near - 1,
            3 => near.wrapping_neg(),
            4 => 1 << [7, 8, 15, 16, 31, 32, 63][self.below(7)],
            5 => u64::MAX - self.next() % 4,
            _ => self.next() >> self.below(64),
        }
    }
}

/// How many forms an instruction is tried in, and on how many inputs each.
const FORMS: usize = 16;
const RUNS: usize = 80;

pub fn compare(root: &Path, seed: u64) -> bool {
    let path = root.join("foundation/arch");
    let read = |name: &str| {
        let text = std::fs::read_to_string(path.join(name)).map_err(|e| e.to_string())?;
        Source::new(text)
    };
    let shared = match read("mod.prvb") {
        Ok(shared) => shared,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let mut right = true;
    for arch in &ARCHES {
        let name = arch.name;
        let source = read(&format!("{name}.prvb"));
        match source.and_then(|source| test(arch, &shared, &source, seed)) {
            Ok(report) => {
                for left_out in &report.left_out {
                    println!("left out: {left_out}");
                }
                for wrong in &report.wrong {
                    eprintln!("error: {name}: {wrong}");
                }
                println!(
                    "{name}: {} instructions in {} forms, {} runs, {} wrong",
                    report.instructions,
                    report.forms,
                    report.runs,
                    report.wrong.len()
                );
                right &= report.wrong.is_empty();
            }
            Err(e) => {
                eprintln!("error: {name}: {e}");
                right = false;
            }
        }
    }
    right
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

fn test(arch: &Arch, shared: &Source, source: &Source, seed: u64) -> Result<Report, String> {
    let contracts = Contracts::new(&[shared, source]);
    let text = &source.text[..];
    let mut report = Report::default();
    let mut random = Random(seed);
    let mut instructions = vec![];
    for (name, f) in source.functions() {
        let Some(i) = instruction(arch, text, name, f)? else {
            continue;
        };
        match i.features.iter().find(|f| !(arch.has)(f)) {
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
        // most operands of one that takes few are refused
        // the constants of a few must fit together: these are tried for longer
        for tried in 0..FORMS * 2000 {
            let found = forms.len() - before;
            if found == FORMS || found > 0 && tried >= FORMS * 20 {
                break;
            }
            if let Some(places) = places(arch, &contracts, text, i, &mut random)? {
                let line = line(arch, i, &places)?;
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
    let mut tried = vec![false; instructions.len()];
    for (n, form) in forms.iter().enumerate() {
        let i = &instructions[form.of];
        let mut kept = 0;
        // most inputs of an instruction whose `needs` ask much are refused
        for _ in 0..RUNS * 20 {
            let state = state(arch, &mut random);
            let unset = random.below(4) == 0;
            let scope = scope(arch, i, form, &state, None, unset);
            if holds(&contracts, text, &i.needs, &scope)?.is_none() {
                runs.push((n, state, unset));
                kept += 1;
            }
            if kept == RUNS {
                break;
            }
        }
        tried[form.of] |= kept != 0;
    }
    for (i, _) in instructions.iter().zip(tried).filter(|(_, tried)| !tried) {
        let why = format!("no input meets the `needs` of `{}`", i.name);
        report.wrong.push(why);
    }
    report.runs = runs.len();
    let lines: Vec<&str> = forms.iter().map(|f| &f.line[..]).collect();
    let inputs: Vec<_> = runs.iter().map(|(n, s, _)| (*n, s)).collect();
    let outputs = match run(arch, &lines, &inputs)? {
        Ok(outputs) => outputs,
        Err(refused) => {
            let says = |(n, why): (usize, String)| format!("`{}`: {why}", forms[n].line);
            report.wrong.extend(refused.into_iter().map(says));
            return Ok(report);
        }
    };
    let mut wrong: BTreeMap<usize, String> = BTreeMap::new();
    // whether each instruction went to its label, and whether it went on
    let mut went = vec![(false, false); instructions.len()];
    for ((n, before, unset), after) in runs.iter().zip(&outputs) {
        let form = &forms[*n];
        let i = &instructions[form.of];
        if wrong.contains_key(&form.of) {
            continue;
        }
        let scope = scope(arch, i, form, before, Some(after), *unset);
        let false_one = holds(&contracts, text, &i.gives, &scope)?;
        let went = &mut went[form.of];
        *went = (went.0 | after.taken, went.1 | !after.taken);
        let why = match (false_one, undeclared(arch, i, form, before, after)) {
            _ if i.flow == Flow::Label && !after.taken => "it does not jump".to_string(),
            _ if i.flow == Flow::On && after.taken => "it jumps, and takes no label".to_string(),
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
    // an input for each way that it can go
    for (of, i) in instructions.iter().enumerate() {
        if i.flow == Flow::Either && went[of] != (true, true) && !wrong.contains_key(&of) {
            let way = if went[of].0 { "always" } else { "never" };
            wrong.insert(of, format!("`{}` {way} jumped in these runs", i.name));
        }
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
    arch: &Arch,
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
            fixed: arch.place(ty),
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
        flow: Flow::On,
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
    let never = f
        .child(Kind::Ret)
        .is_some_and(|r| r.child(Kind::NeverType).is_some());
    i.flow = match i.operands.iter().any(|x| x.ty == "Label") {
        true if never => Flow::Label,
        true => Flow::Either,
        false => Flow::On,
    };
    i.result = result.and_then(|r| r.child(Kind::Param)).and_then(ident);
    Ok(Some(i))
}

/// Operands for `i`, unless its `needs` refuse those that were chosen.
fn places<'a>(
    arch: &Arch,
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
    // two operands in memory are next to each other
    let adjacent = i.needs.iter().any(|e| e.text(text).contains("adjacent("));
    let mut last = None;
    for p in &i.operands {
        let any = |random: &mut Random| random.below(arch.registers.len());
        let place = match p.ty {
            _ if adjacent && let Some(Place::Memory(m)) = last => Place::Neighbour(m, p.bits / 8),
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
        last = Some(place);
        places.insert(p.name, place);
    }
    if memory > 1 {
        return Ok(None);
    }
    let constants = places.iter().filter_map(|(x, p)| match p {
        Place::Constant(c) => Some((*x, Value::number((*c).into()))),
        _ => None,
    });
    let scope = Scope {
        before: constants.collect(),
        operands: operands(arch, &places),
        ..Scope::default()
    };
    // one that speaks of more than the form has no value here, and is for each
    // run
    let refused = |e: &Node<'a>| contracts.value(text, *e, &scope) == Ok(Value::Bool(false));
    if i.needs.iter().any(refused) {
        return Ok(None);
    }
    Ok(Some(places))
}

/// `operand!(x)` for each operand.
fn operands<'a>(arch: &Arch, places: &BTreeMap<&'a str, Place>) -> BTreeMap<&'a str, Value> {
    let form = |p: &Place| {
        let (name, n) = match *p {
            Place::Register(r) => ("Register", (arch.number)(r)),
            Place::Memory(m) => ("Memory", 64 * (1 + m as u64)),
            Place::Neighbour(m, at) => ("Memory", 64 * (1 + m as u64) + u64::from(at)),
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

fn state(arch: &Arch, random: &mut Random) -> State {
    // equal numbers matter to a comparison
    let few = [random.number(), random.number(), random.number()];
    let mut number = || match random.below(3) {
        0 => few[random.below(3)],
        _ => random.number(),
    };
    State {
        registers: arch.registers.iter().map(|_| number()).collect(),
        memory: [[number(), number()], [number(), number()]],
        flags: arch.flags.iter().map(|_| random.below(2) == 0).collect(),
        taken: false,
    }
}

/// What the names of `i` hold before it, and after it once it has run. With
/// `unset`, what it writes held nothing before.
fn scope<'a>(
    arch: &Arch,
    i: &Instruction<'a>,
    form: &Form<'a>,
    before: &State,
    after: Option<&State>,
    unset: bool,
) -> Scope<'a> {
    let mut scope = Scope {
        operands: operands(arch, &form.places),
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
                    Place::Memory(m) => low(s.loaded(m, 0)),
                    Place::Neighbour(m, at) => low(s.loaded(m, at)),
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

impl Arch {
    /// The register or flag that a type of the module is.
    fn place(&self, ty: &str) -> Option<Place> {
        let register = |r: &&str| r.eq_ignore_ascii_case(ty);
        let register = self.registers.iter().position(register);
        let flag = self.flags.iter().position(|(f, _)| *f == ty);
        register.map(Place::Register).or(flag.map(Place::Flag))
    }

    /// The words of a state: the registers, the register of the flags,
    /// whether a jump was taken, and memory.
    fn words(&self) -> usize {
        self.registers.len() + 2 + 4
    }

    fn to_words(&self, s: &State) -> Vec<u64> {
        let flags = self.flags.iter().zip(&s.flags);
        let bit = |all, ((_, bit), on): (&(_, u32), &bool)| all | (*on as u64) << bit;
        let mut words = s.registers.clone();
        words.extend([flags.fold(self.other_flags, bit), s.taken as u64]);
        words.extend(s.memory.as_flattened());
        words
    }

    fn state_of(&self, words: &[u64]) -> State {
        let (registers, rest) = words.split_at(self.registers.len());
        let flag = |(_, bit): &(&str, u32)| rest[0] >> bit & 1 == 1;
        State {
            registers: registers.to_vec(),
            flags: self.flags.iter().map(flag).collect(),
            taken: rest[1] != 0,
            memory: [[rest[2], rest[3]], [rest[4], rest[5]]],
        }
    }
}

/// The line that the assembler reads for `i` with these operands. A label is
/// the `1` after it.
fn line(arch: &Arch, i: &Instruction, places: &BTreeMap<&str, Place>) -> Result<String, String> {
    let mut parts = i.text.split('{');
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let (hole, rest) = part.split_once('}').ok_or("a hole is closed")?;
        let (name, width) = match hole.split_once(':') {
            Some((name, w)) => (name, Some(w.parse::<u32>().map_err(|e| e.to_string())?)),
            None => (hole, None),
        };
        let operand = i.operands.iter().find(|x| x.name == name);
        let operand = operand.ok_or_else(|| format!("`{}` has no `{name}`", i.name))?;
        let bits = width.unwrap_or(operand.bits);
        out.push_str(&match places[name] {
            Place::Register(r) => (arch.part)(arch.registers[r], bits),
            Place::Memory(m) => (arch.memory)(m, bits),
            Place::Neighbour(..) => {
                return Err(format!("the text of `{}` has the address of one", i.name));
            }
            Place::Constant(c) => (arch.constant)(c, bits),
            Place::Address(base, index) => {
                (arch.address)(arch.registers[base], arch.registers[index])
            }
            Place::Label => "1f".to_string(),
            Place::Flag(_) => return Err(format!("`{name}` is a flag")),
        });
        out.push_str(rest);
    }
    Ok(out)
}

/// Something that `form` changed and has no name for.
fn undeclared(
    arch: &Arch,
    i: &Instruction,
    form: &Form,
    before: &State,
    after: &State,
) -> Option<String> {
    let names = i.operands.iter().chain(&i.entries).filter(|x| x.written);
    let written: Vec<_> = names.map(|x| (form.places[x.name], x.bits)).collect();
    let mut expected = after.clone();
    expected.taken = false;
    for &(place, bits) in &written {
        match place {
            Place::Register(r) => expected.registers[r] = before.registers[r],
            Place::Flag(f) => expected.flags[f] = before.flags[f],
            Place::Memory(m) => expected.restore(before, m, 0, bits),
            Place::Neighbour(m, at) => expected.restore(before, m, at, bits),
            _ => {}
        }
    }
    let differs = |a: &[u64], b: &[u64]| a.iter().zip(b).position(|(a, b)| a != b);
    if let Some(r) = differs(&expected.registers, &before.registers) {
        return Some(format!("`{}`", arch.registers[r]));
    }
    if expected.flags != before.flags {
        return Some("a flag".to_string());
    }
    (expected.memory != before.memory).then(|| "memory".to_string())
}

/// The lines that the assembler refuses, each with its reason.
type Refused = Vec<(usize, String)>;

/// Runs line `n` on a state for each `(n, state)`.
fn run(
    arch: &Arch,
    lines: &[&str],
    inputs: &[(usize, &State)],
) -> Result<Result<Vec<State>, Refused>, String> {
    static RUN: AtomicUsize = AtomicUsize::new(0);
    let (process, n) = (std::process::id(), RUN.fetch_add(1, Ordering::Relaxed));
    let dir = std::env::temp_dir().join(format!("proverb-instructions-{process}-{n}"));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let out = run_in(arch, &dir, lines, inputs);
    // only what this run wrote is in the directory
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn run_in(
    arch: &Arch,
    dir: &Path,
    lines: &[&str],
    inputs: &[(usize, &State)],
) -> Result<Result<Vec<State>, Refused>, String> {
    let io = |e: std::io::Error| e.to_string();
    let (assembly, first) = (arch.program)(lines);
    std::fs::write(dir.join("lines.s"), assembly).map_err(io)?;
    std::fs::write(dir.join("main.c"), include_str!("run.c")).map_err(io)?;
    let made = Command::new("clang")
        .args(["-O1", "-o", "run", "main.c", "lines.s"])
        .arg(format!("-DWORDS={}", arch.words()))
        .args(arch.clang)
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
        words.extend(arch.to_words(s));
    }
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let program = dir.join("run");
    let mut command = match arch.emulator {
        Some(emulator) => {
            let mut command = Command::new(emulator);
            command.arg(program);
            command
        }
        None => Command::new(program),
    };
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", arch.emulator.unwrap_or("the program")))?;
    let mut stdin = child.stdin.take().ok_or("no input")?;
    let writer = std::thread::spawn(move || stdin.write_all(&bytes));
    let out = child.wait_with_output().map_err(io)?;
    // a program that stopped early has closed its input
    let _ = writer.join();
    let (words, _) = out.stdout.as_chunks::<8>();
    let words: Vec<u64> = words.iter().map(|b| u64::from_le_bytes(*b)).collect();
    let outputs: Vec<State> = words
        .chunks_exact(arch.words())
        .map(|w| arch.state_of(w))
        .collect();
    if outputs.len() < inputs.len() {
        let (n, s) = inputs[outputs.len()];
        return Err(format!("`{}` faults ({}) on {s:?}", lines[n], out.status));
    }
    Ok(Ok(outputs))
}

#[cfg(all(test, target_arch = "x86_64", target_os = "linux"))]
mod tests {
    use super::{Source, test, x86_64};

    /// What the comparison says of an instruction, with what a contract has
    /// around it.
    fn wrong(declaration: &str) -> Vec<String> {
        let shared = "pub logic fn num(b: bool) -> Nat { if b { 1 } else { 0 } }
            pub logic fn no_memory(o: Operand) -> Prop {
                match o { Operand::Memory(_) => false, _ => true }
            }";
        let source = |text: &str| Source::new(text.to_string()).expect("it parses");
        let report = test(&x86_64::ARCH, &source(shared), &source(declaration), 1);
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
        // a jump that goes on, and one that goes one way only
        let jump = |text: &str, result: &str| {
            wrong(&format!(
                "pub struct Label {{ }}
                #[instruction(\"{text}\")]
                pub trusted \"SDM\" fn jump(to: Label) -> {result};"
            ))
        };
        assert_eq!(jump("jmp {to}", "!"), Vec::<String>::new());
        one(jump("nop", "!"), "does not jump");
        assert_eq!(jump("jc {to}", "(taken: bool)"), Vec::<String>::new());
        one(jump("jmp {to}", "(taken: bool)"), "always jumped");
        one(jump("nop", "(taken: bool)"), "never jumped");
        // no encoding takes two operands in memory
        let mov = "#[instruction(\"mov {d}, {s}\")]
            pub trusted \"SDM\" fn mov(d: &mut Mem<u32>, s: u32) needs(NEEDS)
            gives(@(final!(d) === Mem::Set(s)));";
        one(wrong(&mov.replace("NEEDS", "")), "");
        let fits = mov.replace("NEEDS", "@(unfold!(no_memory(operand!(s))))");
        assert_eq!(wrong(&fits), Vec::<String>::new());
    }
}
