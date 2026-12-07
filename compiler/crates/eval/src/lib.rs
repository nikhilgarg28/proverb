//! The compile-time evaluator: runs checked core (issues/macro-evaluator.md).
//!
//! A port of the Lean model's interpreter, `lean/Proverb/Dyn.lean`, with the
//! same values and the same outcome for every program the model runs. The
//! model's fuel is a bound on the depth of its recursion; here the budget is
//! the one the macro build specifies instead: evaluation steps (one per
//! statement and right-hand side evaluated), live value memory, and call
//! depth. Running out of any of them is the model's "out of fuel".
//!
//! The statements the compiler emits that the model does not have (`ite`,
//! `assert`, `prove`, and the lending scope's `lend`, `unlend`, `store` and
//! `deref`) follow the erased program (core.dyn.erasure): an `assert` that
//! fails aborts, a lent reference is the address of the place it names.

pub mod int;

use int::{Int, Wrong};
use proverb_core::generics::{environment::Environment, runtime};
use proverb_core::syntax::*;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// A value of the evaluator, as in the model.
#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Int(Int),
    Bool(bool),
    Unit,
    Ptr(usize),
    Struct(Vec<(String, Val)>),
    Enum(String, Vec<Val>),
    Arr(Vec<Val>),
    Fn(String),
    Instance(Box<CallTarget>),
    /// the address of a place of a frame, or of a static (frame unused)
    Ref(usize, Path),
    /// a cell that holds nothing
    Empty,
}

impl Val {
    /// The model's `Val.show`.
    pub fn show(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }
    fn write(&self, out: &mut String) {
        use std::fmt::Write;
        let list = |out: &mut String, vs: &[Val]| {
            for (i, v) in vs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                v.write(out);
            }
        };
        match self {
            Val::Int(n) => write!(out, "{n}").unwrap(),
            Val::Bool(b) => write!(out, "{b}").unwrap(),
            Val::Unit => out.push_str("()"),
            Val::Ptr(b) => write!(out, "ptr#{b}").unwrap(),
            Val::Struct(fs) => {
                out.push('{');
                for (i, (f, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(f);
                    out.push_str(": ");
                    v.write(out);
                }
                out.push('}');
            }
            Val::Enum(v, ps) => {
                out.push_str(v);
                out.push('(');
                list(out, ps);
                out.push(')');
            }
            Val::Arr(vs) => {
                out.push('[');
                list(out, vs);
                out.push(']');
            }
            Val::Fn(f) => write!(out, "fn {f}").unwrap(),
            Val::Instance(t) => write!(out, "fn {t:?}").unwrap(),
            Val::Ref(f, p) => write!(out, "&{}@{f}", p.root.name()).unwrap(),
            Val::Empty => out.push_str("<empty>"),
        }
    }

    /// The cells a value occupies, for the memory budget.
    fn cells(&self) -> u64 {
        1 + match self {
            Val::Struct(fs) => fs.iter().map(|(_, v)| v.cells()).sum(),
            Val::Enum(_, vs) | Val::Arr(vs) => vs.iter().map(Val::cells).sum(),
            _ => 0,
        }
    }
}

/// The budget of one evaluation.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// statements and right-hand sides evaluated
    pub steps: u64,
    /// bytes of live values
    pub memory: u64,
    /// frames on the stack, the first included
    pub depth: usize,
}

impl Default for Limits {
    /// The defaults the macro build fixes, for reproducible builds.
    fn default() -> Limits {
        Limits {
            steps: 10_000_000,
            memory: 256 << 20,
            depth: 512,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Steps,
    Memory,
    Depth,
}

/// What a run did.
#[derive(Clone, Debug, PartialEq)]
pub enum Outcome {
    Returned(Val),
    /// a checked operation failed, an `assert` was false, or `abort`
    Aborted,
    /// undefined behaviour (core.dyn.stuck), which checked core never reaches
    Stuck(String),
    Exhausted(Limit),
    /// a call of a trusted or foreign function, where they are not run
    Forbidden(String),
}

impl Outcome {
    /// The model's rendering of an outcome, as the exported fixtures hold it.
    pub fn show(&self) -> String {
        match self {
            Outcome::Returned(v) => format!("returns {}", v.show()),
            Outcome::Aborted => "aborts".into(),
            Outcome::Stuck(why) => format!("stuck: {why}"),
            Outcome::Exhausted(_) => "out of fuel".into(),
            Outcome::Forbidden(f) => format!("stuck: a call of the trusted function {f}"),
        }
    }
}

/// A finished run: its outcome, and for a run that did not return, the
/// functions on the stack when it stopped, outermost first.
#[derive(Debug)]
pub struct Run {
    pub outcome: Outcome,
    pub calls: Vec<String>,
    pub steps: u64,
    /// every function the run called and every static it read: what its
    /// result depends on besides its arguments
    pub reads: BTreeSet<String>,
}

/// Functions the evaluator's user supplies: the `macros` values' operations,
/// for one. A call of a function the host claims never runs its body.
pub trait Host {
    /// Whether the host supplies `function`.
    fn claims(&self, function: &str) -> bool;
    /// The result of a call of a function the host claims, at `types`
    /// (empty for a function that is not generic), with arguments by value.
    fn call(&mut self, function: &str, types: &[Ty], args: &[Val]) -> Result<Val, String>;
}

/// The host that supplies nothing.
pub struct NoHost;

impl Host for NoHost {
    fn claims(&self, _: &str) -> bool {
        false
    }
    fn call(&mut self, f: &str, _: &[Ty], _: &[Val]) -> Result<Val, String> {
        Err(format!("{f} is not supplied"))
    }
}

/// Run `main` of a program, as the model's `runMain`.
pub fn run_main(program: &Program, limits: Limits) -> Run {
    let mut host = NoHost;
    let mut shared = Prepared::new(program);
    let mut m = Machine::new(program, &mut shared, limits, &mut host);
    let outcome = match m.main() {
        Ok(v) => Outcome::Returned(v),
        Err(f) => f.outcome(),
    };
    m.finish(outcome)
}

/// Call a function of the program with values for its by-value parameters.
pub fn call(
    program: &Program,
    function: &str,
    args: Vec<Val>,
    limits: Limits,
    host: &mut dyn Host,
) -> Run {
    Prepared::new(program).call(program, function, args, limits, host)
}

enum Fail {
    Abort,
    Stuck(String),
    Limit(Limit),
    Forbidden(String),
}

impl Fail {
    fn outcome(self) -> Outcome {
        match self {
            Fail::Abort => Outcome::Aborted,
            Fail::Stuck(why) => Outcome::Stuck(why),
            Fail::Limit(l) => Outcome::Exhausted(l),
            Fail::Forbidden(f) => Outcome::Forbidden(f),
        }
    }
}

type R<T> = Result<T, Fail>;

fn stuck<T>(why: impl Into<String>) -> R<T> {
    Err(Fail::Stuck(why.into()))
}

enum Sig {
    Next,
    Ret(Val),
    Brk(String),
    Cont(String),
}

#[derive(Clone)]
enum Slot {
    Own(Val),
    Ref(usize, Path),
}

impl Slot {
    fn cells(&self) -> u64 {
        match self {
            Slot::Own(v) => v.cells(),
            Slot::Ref(..) => 1,
        }
    }
}

/// A frame, most recent binding last; a name's binding is its last.
type Frame = Vec<(String, Slot)>;

/// A resolved place: a local or static, and the steps into its value.
#[derive(Clone, Debug, PartialEq)]
pub struct Path {
    pub root: Root,
    pub steps: Vec<Step>,
}

impl Path {
    fn new(root: Root, steps: Vec<Step>) -> Path {
        Path { root, steps }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    Field(String),
    Elem(u64),
    /// elements `lo..hi`
    Range(u64, u64),
}

/// The steps of a place reached through a reference to `base`: an element
/// or range of a range is one of the underlying array.
fn extend(mut base: Vec<Step>, more: &[Step]) -> Vec<Step> {
    for s in more {
        match (base.last_mut(), s) {
            (Some(Step::Range(l0, _)), Step::Elem(i)) => {
                let e = Step::Elem(*l0 + i);
                *base.last_mut().unwrap() = e;
            }
            (Some(Step::Range(l0, _)), Step::Range(lo, hi)) => {
                let r = Step::Range(*l0 + lo, *l0 + hi);
                *base.last_mut().unwrap() = r;
            }
            _ => base.push(s.clone()),
        }
    }
    base
}

/// Store `v` at `steps` inside `target`, giving the cells it replaced.
fn put(target: &mut Val, steps: &[Step], v: Val) -> Result<u64, String> {
    let Some((first, rest)) = steps.split_first() else {
        let old = target.cells();
        *target = v;
        return Ok(old);
    };
    match first {
        Step::Field(f) => {
            if *target == Val::Empty {
                *target = Val::Struct(Vec::new());
            }
            let Val::Struct(fs) = target else {
                return Err("field of a value that is not a struct".into());
            };
            match fs.iter_mut().position(|(g, _)| g == f) {
                Some(i) => put(&mut fs[i].1, rest, v),
                None if rest.is_empty() => {
                    fs.push((f.clone(), v));
                    Ok(0)
                }
                None => {
                    fs.push((f.clone(), Val::Empty));
                    put(&mut fs.last_mut().unwrap().1, rest, v)
                }
            }
        }
        Step::Elem(i) => match target {
            Val::Arr(vs) => {
                let n = vs.len();
                match vs.get_mut(*i as usize) {
                    Some(w) => put(w, rest, v),
                    None => Err(format!("an index outside the array: {i} of {n}")),
                }
            }
            _ => Err("an element of a value that is not an array".into()),
        },
        Step::Range(..) => Err("a write this model does not have".into()),
    }
}

/// What every run of a program shares: its functions by name, and the
/// generic entries resolved so far. Keep one to run a program many times.
pub struct Prepared {
    /// whether trusted functions run (the model's primitives); macro code
    /// may not call one (`macro.fn.code`)
    pub trusted: bool,
    fns: HashMap<String, usize>,
    instances: Vec<(CallTarget, Rc<FnDecl>)>,
    statics: Vec<(String, Val)>,
}

impl Prepared {
    pub fn new(program: &Program) -> Prepared {
        let mut fns = HashMap::new();
        for (i, f) in program.fns.iter().enumerate() {
            fns.entry(f.name.clone()).or_insert(i);
        }
        Prepared {
            trusted: true,
            fns,
            instances: Vec::new(),
            statics: program
                .statics
                .iter()
                .filter_map(|s| term_val(&s.init).map(|v| (s.name.clone(), v)))
                .collect(),
        }
    }

    /// Call a generic function of `program` at `types`, with values for its
    /// by-value parameters.
    pub fn call_generic(
        &mut self,
        program: &Program,
        function: &str,
        types: Vec<Ty>,
        args: Vec<Val>,
        limits: Limits,
        host: &mut dyn Host,
    ) -> Run {
        let mut m = Machine::new(program, self, limits, host);
        let outcome = match m.call_generic(function, types, args) {
            Ok(v) => Outcome::Returned(v),
            Err(f) => f.outcome(),
        };
        m.finish(outcome)
    }

    /// Call a function of `program`, which this was prepared for, with
    /// values for its by-value parameters.
    pub fn call(
        &mut self,
        program: &Program,
        function: &str,
        args: Vec<Val>,
        limits: Limits,
        host: &mut dyn Host,
    ) -> Run {
        let mut m = Machine::new(program, self, limits, host);
        let outcome = match m.call_values(function, args) {
            Ok(v) => Outcome::Returned(v),
            Err(f) => f.outcome(),
        };
        m.finish(outcome)
    }
}

struct Machine<'p, 'h> {
    trusted: bool,
    host: &'h mut dyn Host,
    program: &'p Program,
    fns: &'h HashMap<String, usize>,
    env: Environment<'p>,
    instances: &'h mut Vec<(CallTarget, Rc<FnDecl>)>,
    stack: Vec<Frame>,
    /// the function of each frame but the first
    names: Vec<String>,
    heap: Vec<Option<Val>>,
    statics: Vec<(String, Val)>,
    limits: Limits,
    steps: u64,
    /// cells of the values held by frames, the heap and the statics
    live: u64,
    max_cells: u64,
    reads: RefCell<BTreeSet<String>>,
}

impl<'p, 'h> Machine<'p, 'h> {
    fn new(
        program: &'p Program,
        shared: &'h mut Prepared,
        limits: Limits,
        host: &'h mut dyn Host,
    ) -> Machine<'p, 'h> {
        let Prepared {
            trusted,
            fns,
            instances,
            statics,
        } = shared;
        let statics = statics.clone();
        let live = statics.iter().map(|(_, v)| v.cells()).sum();
        Machine {
            trusted: *trusted,
            host,
            program,
            fns,
            env: Environment::new(program),
            instances,
            stack: vec![Vec::new()],
            names: Vec::new(),
            heap: Vec::new(),
            statics,
            limits,
            steps: 0,
            live,
            max_cells: limits.memory / std::mem::size_of::<Val>() as u64,
            reads: RefCell::default(),
        }
    }

    fn function(&self, name: &str) -> Option<&'p FnDecl> {
        self.fns.get(name).map(|&i| &self.program.fns[i])
    }

    fn finish(self, outcome: Outcome) -> Run {
        let calls = if matches!(outcome, Outcome::Returned(_)) {
            Vec::new()
        } else {
            self.names
        };
        Run {
            outcome,
            calls,
            steps: self.steps,
            reads: self.reads.into_inner(),
        }
    }

    fn main(&mut self) -> R<Val> {
        let Some(d) = self.function("main") else {
            return stuck("no main");
        };
        let Some(body) = &d.body else {
            return stuck("main has no body");
        };
        match self.exec(body)? {
            Sig::Ret(v) => Ok(v),
            _ => stuck("main ended without returning"),
        }
    }

    fn call_values(&mut self, f: &str, args: Vec<Val>) -> R<Val> {
        let Some(d) = self.function(f) else {
            return stuck(format!("call of unknown function {f}"));
        };
        self.call_decl(d, args)
    }

    fn call_generic(&mut self, f: &str, types: Vec<Ty>, args: Vec<Val>) -> R<Val> {
        let d = self.entry(&CallTarget::Function(f.to_string(), types, Vec::new()))?;
        self.call_decl(&d, args)
    }

    fn call_decl(&mut self, d: &FnDecl, args: Vec<Val>) -> R<Val> {
        let f = d.name.as_str();
        let Some(body) = &d.body else {
            return stuck(format!("{f} has no body"));
        };
        if d.params.len() != args.len() || d.params.iter().any(|p| p.mode != Mode::Val) {
            return stuck("wrong arguments");
        }
        let frame = d
            .params
            .iter()
            .zip(args)
            .map(|(p, v)| (p.name.clone(), Slot::Own(v)))
            .collect();
        self.enter_frame(f, frame)?;
        match self.exec(body)? {
            Sig::Ret(v) => {
                self.leave_frame();
                Ok(v)
            }
            _ => stuck(format!("{f} ended without returning")),
        }
    }

    // ---- budget ----

    fn step(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps > self.limits.steps {
            return Err(Fail::Limit(Limit::Steps));
        }
        Ok(())
    }

    /// Account for a change of the live cells from `old` to `new`.
    fn charge(&mut self, old: u64, new: u64) -> R<()> {
        self.live = (self.live + new).saturating_sub(old);
        if self.live > self.max_cells {
            return Err(Fail::Limit(Limit::Memory));
        }
        Ok(())
    }

    /// Refuse a value of `cells` cells before it is built.
    fn room(&self, cells: u64) -> R<()> {
        if self.live.saturating_add(cells) > self.max_cells {
            return Err(Fail::Limit(Limit::Memory));
        }
        Ok(())
    }

    fn enter_frame(&mut self, name: &str, frame: Frame) -> R<()> {
        if self.stack.len() >= self.limits.depth {
            return Err(Fail::Limit(Limit::Depth));
        }
        let cells = frame.iter().map(|(_, s)| s.cells()).sum();
        self.charge(0, cells)?;
        self.stack.push(frame);
        self.names.push(name.to_string());
        Ok(())
    }

    fn leave_frame(&mut self) {
        let frame = self.stack.pop().unwrap();
        self.names.pop();
        let cells: u64 = frame.iter().map(|(_, s)| s.cells()).sum();
        self.live -= cells.min(self.live);
    }

    // ---- frames ----

    fn cur(&self) -> usize {
        self.stack.len() - 1
    }

    fn slot(&self, fi: usize, x: &str) -> R<&Slot> {
        let Some(fr) = self.stack.get(fi) else {
            return stuck("no such frame");
        };
        match fr.iter().rev().find(|(y, _)| y == x) {
            Some((_, s)) => Ok(s),
            None => stuck(format!("use of {x}, which is not in scope")),
        }
    }

    fn bind(&mut self, x: &str, s: Slot) -> R<()> {
        self.charge(0, s.cells())?;
        let cur = self.cur();
        self.stack[cur].push((x.to_string(), s));
        Ok(())
    }

    fn unbind(&mut self, x: &str) {
        let cur = self.cur();
        let fr = &mut self.stack[cur];
        if let Some(i) = fr.iter().rposition(|(y, _)| y == x) {
            let (_, s) = fr.remove(i);
            self.live -= s.cells().min(self.live);
        }
    }

    fn ix(&self, fi: usize, i: &Ix) -> R<u64> {
        match i {
            Ix::Lit(n) => Ok(*n),
            // an index read through a hold reads the held place
            Ix::Loc(y) => match self.read_ref(fi, &Path::new(Root::Loc(y.clone()), vec![]))? {
                Val::Int(n) => match n.small() {
                    Some(k) if k < 0 => stuck("a negative index"),
                    _ => Ok(n.to_nat() as u64),
                },
                _ => stuck(format!("the index {y} is not an integer")),
            },
        }
    }

    /// A place as a path, its indices replaced by their values in frame `fi`.
    fn path(&self, fi: usize, p: &Place) -> R<Path> {
        let loc = |x: &String| Root::Loc(x.clone());
        Ok(match p {
            Place::Loc(x) => Path::new(loc(x), vec![]),
            Place::Stat(x) => Path::new(Root::Stat(x.clone()), vec![]),
            Place::Field(x, f) => Path::new(loc(x), vec![Step::Field(f.clone())]),
            Place::Elem(r, i) => Path::new(r.clone(), vec![Step::Elem(self.ix(fi, i)?)]),
            Place::Range(r, lo, hi) => Path::new(
                r.clone(),
                vec![Step::Range(self.ix(fi, lo)?, self.ix(fi, hi)?)],
            ),
        })
    }

    /// Follow bindings to the frame and path that own the storage. A
    /// static resolves to itself.
    fn resolve(&self, mut fi: usize, mut p: Path) -> R<(usize, Path)> {
        for _ in 0..self.stack.len() + 1 {
            let Root::Loc(x) = &p.root else {
                return Ok((fi, p));
            };
            match self.slot(fi, x)? {
                Slot::Own(_) => return Ok((fi, p)),
                Slot::Ref(fj, q) => {
                    p = Path::new(q.root.clone(), extend(q.steps.clone(), &p.steps));
                    fi = *fj;
                }
            }
        }
        stuck("reference chain too long")
    }

    fn root_val(&self, fi: usize, r: &Root) -> R<&Val> {
        match r {
            Root::Stat(x) => match self.statics.iter().find(|(y, _)| y == x) {
                Some((_, v)) => {
                    self.note(x);
                    Ok(v)
                }
                None => stuck(format!("unknown static {x}")),
            },
            Root::Loc(x) => match self.slot(fi, x)? {
                Slot::Own(v) => Ok(v),
                Slot::Ref(..) => stuck("unresolved reference"),
            },
        }
    }

    /// The value at a resolved path; a field of a cell that holds nothing
    /// holds nothing.
    fn read_path(&self, fi: usize, p: &Path) -> R<Val> {
        let mut v = self.root_val(fi, &p.root)?;
        for (k, s) in p.steps.iter().enumerate() {
            v = match (s, v) {
                (Step::Field(f), Val::Struct(fs)) => match fs.iter().find(|(g, _)| g == f) {
                    Some((_, w)) => w,
                    None => return Ok(Val::Empty),
                },
                (Step::Field(_), Val::Empty) => return Ok(Val::Empty),
                (Step::Field(_), _) => return stuck("field of a value that is not a struct"),
                (Step::Elem(i), Val::Arr(vs)) => match vs.get(*i as usize) {
                    Some(w) => w,
                    None => {
                        return stuck(format!("an index outside the array: {i} of {}", vs.len()));
                    }
                },
                (Step::Elem(_), _) => {
                    return stuck("an element of a value that is not an array");
                }
                (Step::Range(lo, hi), Val::Arr(vs)) if k + 1 == p.steps.len() => {
                    return if lo <= hi && *hi <= vs.len() as u64 {
                        Ok(Val::Arr(vs[*lo as usize..*hi as usize].to_vec()))
                    } else {
                        stuck("a range outside the array")
                    };
                }
                (Step::Range(..), Val::Arr(_)) => {
                    return stuck("a place of a range this model does not have");
                }
                (Step::Range(..), _) => return stuck("a range of a value that is not an array"),
            };
        }
        Ok(v.clone())
    }

    /// Read a path of frame `frame`, following references.
    fn read_ref(&self, frame: usize, p: &Path) -> R<Val> {
        let (fi, q) = self.resolve(frame, p.clone())?;
        let r = self.read_path(fi, &q)?;
        if r == Val::Empty {
            return stuck(format!("read of an empty cell at {p:?}"));
        }
        Ok(r)
    }

    fn read(&self, p: &Place) -> R<Val> {
        let path = self.path(self.cur(), p)?;
        let (fi, q) = self.resolve(self.cur(), path)?;
        let r = self.read_path(fi, &q)?;
        if r == Val::Empty {
            return stuck(format!("read of an empty cell at {p:?}"));
        }
        Ok(r)
    }

    /// Write at a path of frame `frame`, following references.
    fn write_ref(&mut self, frame: usize, p: Path, v: Val) -> R<()> {
        let (fi, q) = self.resolve(frame, p)?;
        let Root::Loc(x) = &q.root else {
            return stuck("a write to a static");
        };
        if let Some(Step::Range(..)) = q.steps.last() {
            return stuck("a write to a range as a whole");
        }
        if let Slot::Ref(..) = self.slot(fi, x)? {
            return stuck("unresolved reference");
        }
        let new = v.cells();
        // The model sets every binding of the name to the new value of its
        // last binding.
        let bindings: Vec<usize> = (self.stack[fi].iter().enumerate())
            .filter(|(_, (y, _))| y == x)
            .map(|(i, _)| i)
            .collect();
        let last = *bindings.last().unwrap();
        let Slot::Own(root) = &mut self.stack[fi][last].1 else {
            unreachable!()
        };
        let old = match put(root, &q.steps, v) {
            Ok(old) => old,
            Err(why) => return stuck(why),
        };
        self.charge(old, new)?;
        if bindings.len() > 1 {
            let Slot::Own(value) = &self.stack[fi][last].1 else {
                unreachable!()
            };
            let value = value.clone();
            for &i in &bindings[..bindings.len() - 1] {
                let old = self.stack[fi][i].1.cells();
                self.stack[fi][i].1 = Slot::Own(value.clone());
                self.charge(old, value.cells())?;
            }
        }
        Ok(())
    }

    fn write(&mut self, p: &Place, v: Val) -> R<()> {
        let path = self.path(self.cur(), p)?;
        self.write_ref(self.cur(), path, v)
    }

    fn len(&self, p: &Place) -> R<u64> {
        let (fi, q) = self.arg_place(p)?;
        match q.steps.last() {
            Some(Step::Range(lo, hi)) => Ok(hi.saturating_sub(*lo)),
            _ => match self.read_path(fi, &q)? {
                Val::Arr(vs) => Ok(vs.len() as u64),
                _ => stuck("the length of a value that is not an array"),
            },
        }
    }

    fn operand(&self, o: &Operand) -> R<Val> {
        Ok(match o {
            Operand::Copy(p) | Operand::Move(p) => return self.read(p),
            Operand::Nat(n) => Val::Int(Int::S(i128::from(*n))),
            Operand::Integer(_, _, n) | Operand::TargetInteger(_, _, n) => match Int::parse(n) {
                Some(n) => Val::Int(n),
                None => return stuck(format!("the integer literal {n}")),
            },
            Operand::Char(c) => Val::Int(Int::S(i128::from(*c))),
            Operand::Bool(b) => Val::Bool(*b),
            Operand::Unit => Val::Unit,
            Operand::FnAddr(f) => Val::Fn(f.clone()),
            Operand::FnInstance(t) => Val::Instance(Box::new(t.clone())),
        })
    }

    fn operands<'a>(&self, os: impl IntoIterator<Item = &'a Operand>) -> R<Vec<Val>> {
        os.into_iter().map(|o| self.operand(o)).collect()
    }

    fn arg_place(&self, p: &Place) -> R<(usize, Path)> {
        let path = self.path(self.cur(), p)?;
        self.resolve(self.cur(), path)
    }

    fn bind_args(&self, params: &[Param], args: &[Arg]) -> R<Frame> {
        if params.len() != args.len() {
            return stuck("wrong number of arguments");
        }
        params
            .iter()
            .zip(args)
            .map(|(p, a)| {
                let slot = match a {
                    Arg::Val(o) => Slot::Own(self.operand(o)?),
                    Arg::Shr(q) | Arg::Mut(q) => {
                        let (fi, r) = self.arg_place(q)?;
                        Slot::Ref(fi, r)
                    }
                };
                Ok((p.name.clone(), slot))
            })
            .collect()
    }

    fn arg_vals(&self, args: &[Arg]) -> R<Vec<Val>> {
        args.iter()
            .map(|a| match a {
                Arg::Val(o) => self.operand(o),
                _ => stuck("a trusted primitive takes its arguments by value in this model"),
            })
            .collect()
    }

    // ---- the trusted primitives ----

    fn trusted(&mut self, f: &str, args: Vec<Val>) -> R<Val> {
        match (f, args.as_slice()) {
            ("alloc", []) => {
                self.charge(0, 1)?;
                self.heap.push(Some(Val::Empty));
                Ok(Val::Ptr(self.heap.len() - 1))
            }
            ("init", [Val::Ptr(b), v]) => match self.heap.get(*b) {
                Some(Some(old)) => {
                    let (o, n) = (old.cells(), v.cells());
                    self.heap[*b] = Some(v.clone());
                    self.charge(o, n)?;
                    Ok(Val::Unit)
                }
                _ => stuck("write through a pointer to a freed block"),
            },
            ("read", [Val::Ptr(b)]) => match self.heap.get(*b) {
                Some(Some(Val::Empty)) => stuck("read of an empty heap cell"),
                Some(Some(v)) => Ok(v.clone()),
                _ => stuck("read through a pointer to a freed block"),
            },
            ("take", [Val::Ptr(b)]) => match self.heap.get_mut(*b) {
                Some(Some(Val::Empty)) => stuck("read of an empty heap cell"),
                Some(Some(v)) => {
                    let v = std::mem::replace(v, Val::Empty);
                    self.charge(v.cells(), 1)?;
                    Ok(v)
                }
                _ => stuck("read through a pointer to a freed block"),
            },
            ("free", [Val::Ptr(b)]) => match self.heap.get(*b) {
                Some(Some(old)) => {
                    let o = old.cells();
                    self.heap[*b] = None;
                    self.charge(o, 0)?;
                    Ok(Val::Unit)
                }
                _ => stuck("free of a block that is not live"),
            },
            _ => Ok(Val::Unit),
        }
    }

    /// The lifetime library's accessors: `lend` yields the place it is
    /// given; `deref` yields the place a reference holds.
    fn access(&self, f: &str, args: &[Arg]) -> R<(usize, Path)> {
        if f.starts_with("lend") {
            match args {
                [Arg::Shr(p)] | [Arg::Mut(p)] => self.arg_place(p),
                _ => stuck(format!("{f}: wrong arguments")),
            }
        } else if f.starts_with("Ref.deref") || f.starts_with("RefMut.deref") {
            match args {
                [Arg::Val(o)] => match self.operand(o)? {
                    Val::Ref(fi, q) => Ok((fi, q)),
                    _ => stuck("a read through a value that is not a reference"),
                },
                _ => stuck(format!("{f}: wrong arguments")),
            }
        } else {
            stuck(format!("{f}: an accessor this model does not run"))
        }
    }

    /// The lending scopes' `enter` and `exit`.
    fn scope(&self, f: &str, args: &[Arg]) -> Option<R<Val>> {
        if f.starts_with("Lending.enter") || f.starts_with("LendingMut.enter") {
            Some(match args {
                [Arg::Shr(p)] => self.arg_place(p).map(|(fi, q)| Val::Ref(fi, q)),
                _ => stuck(format!("{f}: wrong arguments")),
            })
        } else if f.starts_with("Lending.exit") || f.starts_with("LendingMut.exit") {
            Some(Ok(Val::Unit))
        } else {
            None
        }
    }

    // ---- statements ----

    fn exec(&mut self, s: &Stmt) -> R<Sig> {
        self.step()?;
        match s {
            Stmt::Skip
            | Stmt::Step(..)
            | Stmt::Take(..)
            | Stmt::Put(..)
            | Stmt::Unpack(..)
            | Stmt::Destruct(..)
            | Stmt::Pack(..)
            | Stmt::Let(..)
            | Stmt::Prove(..)
            | Stmt::Unlend(..) => Ok(Sig::Next),
            Stmt::Block(ss) => {
                for s in ss {
                    match self.exec(s)? {
                        Sig::Next => {}
                        sig => return Ok(sig),
                    }
                }
                Ok(Sig::Next)
            }
            Stmt::Var(x, _) => {
                self.bind(x, Slot::Own(Val::Empty))?;
                Ok(Sig::Next)
            }
            Stmt::Assign(p, r) => {
                let v = self.rval(r)?;
                self.write(p, v)?;
                Ok(Sig::Next)
            }
            Stmt::Ite(o, a, b) => match self.operand(o)? {
                Val::Bool(true) => self.exec(a),
                Val::Bool(false) => self.exec(b),
                _ => stuck("branch on a value that is not a bool"),
            },
            Stmt::CasePlace(access, p, arms) => {
                let v = self.read(p)?;
                let binds = match &v {
                    Val::Enum(tag, _) => arms
                        .iter()
                        .find(|a| a.variant == *tag)
                        .is_some_and(|a| !a.binds.is_empty()),
                    _ => false,
                };
                match access {
                    _ if !binds => self.case(v, arms),
                    // the payload moves out; the place is left empty
                    proverb_core::CaseAccess::MoveBound => {
                        self.write(p, Val::Empty)?;
                        self.case(v, arms)
                    }
                    _ => stuck("outside this model: a payload bound by reference"),
                }
            }
            Stmt::CaseE(o, arms) => {
                let v = self.operand(o)?;
                self.case(v, arms)
            }
            Stmt::ReturnPlace(..) => stuck("outside this model: a function that returns a place"),
            Stmt::EliminateFalse => stuck("a branch the proofs say is not reached"),
            Stmt::HoldCallInstance(..) | Stmt::EnterInstance(..) => {
                stuck("outside this model: a generic accessor or scope")
            }
            Stmt::Loop(l, body) => loop {
                match self.exec(body)? {
                    Sig::Next => {}
                    Sig::Cont(m) if m == *l => {}
                    Sig::Brk(m) if m == *l => return Ok(Sig::Next),
                    sig => return Ok(sig),
                }
                self.step()?;
            },
            Stmt::Brk(l) => Ok(Sig::Brk(l.clone())),
            Stmt::Cont(l) => Ok(Sig::Cont(l.clone())),
            Stmt::Ret(o, _) => Ok(Sig::Ret(self.operand(o)?)),
            Stmt::Abort => Err(Fail::Abort),
            Stmt::Assert(o) => match self.operand(o)? {
                Val::Bool(true) => Ok(Sig::Next),
                Val::Bool(false) => Err(Fail::Abort),
                _ => stuck("an assertion of a value that is not a bool"),
            },
            Stmt::End(x) => {
                if !self.stack[self.cur()].iter().any(|(y, _)| y == x) {
                    return stuck(format!("end of {x}, which is not in scope"));
                }
                self.unbind(x);
                Ok(Sig::Next)
            }
            Stmt::Drop(p) => {
                self.write(p, Val::Empty)?;
                Ok(Sig::Next)
            }
            Stmt::Hold(x, _, p) => {
                let (fi, q) = self.arg_place(p)?;
                self.bind(x, Slot::Ref(fi, q))?;
                Ok(Sig::Next)
            }
            Stmt::HoldCall(x, f, args, _, _) => match self.function(f) {
                Some(d) if d.body.is_none() => {
                    let (fi, q) = self.access(f, args)?;
                    self.bind(x, Slot::Ref(fi, q))?;
                    Ok(Sig::Next)
                }
                Some(_) => stuck(format!(
                    "outside this model: the accessor {f}, which has a body"
                )),
                None => stuck(format!("call of unknown function {f}")),
            },
            Stmt::Release(x) => {
                self.unbind(x);
                Ok(Sig::Next)
            }
            Stmt::Enter(v, f, x, _) => match self.scope(f, &[Arg::Shr(Place::Loc(x.clone()))]) {
                Some(r) => {
                    let val = r?;
                    self.bind(v, Slot::Own(val))?;
                    Ok(Sig::Next)
                }
                None => stuck(format!("outside this model: the scope {f}")),
            },
            Stmt::Lend(r, x, _, _) => {
                let (fi, q) = self.arg_place(&Place::Loc(x.clone()))?;
                self.bind(r, Slot::Own(Val::Ref(fi, q)))?;
                Ok(Sig::Next)
            }
            Stmt::Store(r, o, _) => {
                let v = self.operand(o)?;
                match self.read(&Place::Loc(r.clone()))? {
                    Val::Ref(fi, q) => self.write_ref(fi, q, v)?,
                    _ => return stuck("a write through a value that is not a reference"),
                }
                Ok(Sig::Next)
            }
        }
    }

    fn case(&mut self, v: Val, arms: &[proverb_core::Arm]) -> R<Sig> {
        match v {
            Val::Enum(v, ps) => {
                let Some(arm) = arms.iter().find(|a| a.variant == v) else {
                    return stuck(format!("no arm for {v}"));
                };
                // the first of the arm's names is the one a lookup finds
                let binds: Vec<_> = arm.binds.iter().zip(ps).collect();
                for (x, pv) in binds.into_iter().rev() {
                    self.bind(x, Slot::Own(pv))?;
                }
                self.exec(&arm.body)
            }
            Val::Bool(b) => {
                let name = if b { "true" } else { "false" };
                match arms.iter().find(|a| a.variant == name) {
                    Some(arm) if arm.binds.is_empty() => self.exec(&arm.body),
                    _ => stuck(format!("no arm for {b}")),
                }
            }
            _ => stuck("branch on a value that is not a tag"),
        }
    }

    fn rval(&mut self, r: &RVal) -> R<Val> {
        self.step()?;
        match r {
            RVal::Use(o) | RVal::Unary(_, o) => self.operand(o),
            RVal::Prim(op, a, b) => {
                let x = self.operand(a)?;
                let y = self.operand(b)?;
                prim(op, x, y)
            }
            RVal::Struct(_, fields) | RVal::Construct(_, fields) => {
                let vs = self.operands(fields.iter().map(|(_, o)| o))?;
                let v = Val::Struct(fields.iter().map(|(f, _)| f.clone()).zip(vs).collect());
                self.room(v.cells())?;
                Ok(v)
            }
            RVal::Enum(_, v, args) | RVal::Variant(_, v, args) => {
                let vs = self.operands(args)?;
                Ok(Val::Enum(v.clone(), vs))
            }
            RVal::Array(os) => {
                let v = Val::Arr(self.operands(os)?);
                self.room(v.cells())?;
                Ok(v)
            }
            RVal::EmptyArray(_) => Ok(Val::Arr(Vec::new())),
            RVal::ArrayRepeat(elem, count) => {
                let v = self.operand(elem)?;
                self.room(v.cells().saturating_mul(*count))?;
                Ok(Val::Arr(vec![v; *count as usize]))
            }
            RVal::Len(p) => Ok(Val::Int(Int::S(i128::from(self.len(p)?)))),
            RVal::CallPtr(o, args) => match self.operand(o)? {
                Val::Fn(f) => self.call_fn(&f, args),
                Val::Instance(t) => self.call_instance(&t, args),
                _ => stuck("a call through a value that is not a function pointer"),
            },
            RVal::Call(f, args, _, _) => self.call_fn(f, args),
            RVal::Instance(t, args, _, _) => self.call_instance(t, args),
            RVal::Deref(r, _) => match self.read(&Place::Loc(r.clone()))? {
                Val::Ref(fi, q) => self.read_ref(fi, &q),
                _ => stuck("a read through a value that is not a reference"),
            },
        }
    }

    fn run_body(&mut self, name: &str, params: &[Param], body: &Stmt, args: &[Arg]) -> R<Val> {
        let frame = self.bind_args(params, args)?;
        self.enter_frame(name, frame)?;
        match self.exec(body)? {
            Sig::Ret(v) => {
                self.leave_frame();
                Ok(v)
            }
            _ => stuck(format!("{name} ended without returning")),
        }
    }

    fn note(&self, name: &str) {
        let mut reads = self.reads.borrow_mut();
        if !reads.contains(name) {
            reads.insert(name.to_string());
        }
    }

    /// A call the host supplies, if it does.
    fn hosted(&mut self, f: &str, types: &[Ty], args: &[Arg]) -> Option<R<Val>> {
        if !self.host.claims(f) {
            return None;
        }
        // the host reads what an argument by `&` or `&mut` refers to
        let vals: R<Vec<Val>> = args
            .iter()
            .map(|a| match a {
                Arg::Val(o) => self.operand(o),
                Arg::Shr(p) | Arg::Mut(p) => self.read(p),
            })
            .collect();
        let vals = match vals {
            Ok(v) => v,
            Err(e) => return Some(Err(e)),
        };
        Some(self.host.call(f, types, &vals).map_err(Fail::Stuck))
    }

    fn call_fn(&mut self, f: &str, args: &[Arg]) -> R<Val> {
        self.note(f);
        if let Some(r) = self.hosted(f, &[], args) {
            return r;
        }
        let Some(d) = self.function(f) else {
            return stuck(format!("call of unknown function {f}"));
        };
        match &d.body {
            None => match self.scope(f, args) {
                Some(r) => r,
                None if !self.trusted => Err(Fail::Forbidden(f.to_string())),
                None => {
                    let vs = self.arg_vals(args)?;
                    self.trusted(f, vs)
                }
            },
            Some(body) => self.run_body(f, &d.params, body, args),
        }
    }

    /// The definition of a generic entry at its types.
    fn entry(&mut self, target: &CallTarget) -> R<Rc<FnDecl>> {
        Ok(match self.instances.iter().find(|(t, _)| t == target) {
            Some((_, d)) => d.clone(),
            None => {
                let d = match runtime::template(&mut self.env, target) {
                    Ok(t) => Rc::new(t.substitution.function(t.definition)),
                    Err(why) => return stuck(why),
                };
                self.instances.push((target.clone(), d.clone()));
                d
            }
        })
    }

    fn call_instance(&mut self, target: &CallTarget, args: &[Arg]) -> R<Val> {
        if let CallTarget::Function(f, types, _) = target
            && let Some(r) = self.hosted(f, types, args)
        {
            self.note(f);
            return r;
        }
        let d = self.entry(target)?;
        self.note(&d.name);
        let Some(body) = &d.body else {
            return stuck("a generic runtime entry has no body or validated intrinsic binding");
        };
        self.run_body(&d.name, &d.params, body, args)
    }
}

/// A primitive operation (core.check.prim), as the model's `evalPrim`.
fn prim(op: &str, a: Val, b: Val) -> R<Val> {
    if let Some((base, bits, signed)) = proverb_core::intern::integer_op(op)
        && let (Val::Int(x), Val::Int(y)) = (&a, &b)
    {
        return match int::eval(base, bits, signed, *x, *y) {
            Ok(z) => Ok(Val::Int(z)),
            Err(Wrong::Invalid) => stuck("invalid integer operands"),
            Err(Wrong::RemainderOverflow) => stuck("signed remainder overflow"),
            Err(Wrong::Overflow) => Err(Fail::Abort),
        };
    }
    const U32: i128 = 1 << 32;
    let small = |x: Int| x.small();
    Ok(match (op, a, b) {
        ("eq", Val::Int(x), Val::Int(y)) => Val::Bool(x == y),
        ("lt", Val::Int(x), Val::Int(y)) => Val::Bool(x < y),
        ("ne", Val::Int(x), Val::Int(y)) => Val::Bool(x != y),
        ("eq", Val::Bool(x), Val::Bool(y)) => Val::Bool(x == y),
        ("lt", Val::Bool(x), Val::Bool(y)) => Val::Bool(!x && y),
        ("ne", Val::Bool(x), Val::Bool(y)) => Val::Bool(x != y),
        ("band", Val::Bool(x), Val::Bool(y)) => Val::Bool(x && y),
        ("bor", Val::Bool(x), Val::Bool(y)) => Val::Bool(x || y),
        ("bxor", Val::Bool(x), Val::Bool(y)) => Val::Bool(x != y),
        (op, Val::Int(x), Val::Int(y)) => {
            let (Some(x), Some(y)) = (small(x), small(y)) else {
                return stuck(format!("primitive {op} applied to the wrong values"));
            };
            let nat = |v: i128| v.max(0) as u128;
            let int = |n: i128| Val::Int(Int::S(n));
            match op {
                "add" => match x.checked_add(y) {
                    Some(z) if z < U32 => int(z),
                    _ => return Err(Fail::Abort),
                },
                "sub" => {
                    if y <= x {
                        int(x - y)
                    } else {
                        return Err(Fail::Abort);
                    }
                }
                "mul" => match x.checked_mul(y) {
                    Some(z) if z < U32 => int(z),
                    _ => return Err(Fail::Abort),
                },
                "div" if y == 0 => return stuck("division by zero"),
                "div" => int(x.div_euclid(y)),
                "mod" if y == 0 => return stuck("remainder by zero"),
                "mod" => int(x.rem_euclid(y)),
                "shl32" | "shr32" if !(0..32).contains(&y) => {
                    return stuck("shift count out of range");
                }
                "shl32" => int(((nat(x) << y) % (U32 as u128)) as i128),
                "shr32" => int((nat(x) >> y) as i128),
                "band" => int((nat(x) & nat(y)) as i128),
                "bor" => int((nat(x) | nat(y)) as i128),
                "bxor" => int((nat(x) ^ nat(y)) as i128),
                _ => return stuck(format!("primitive {op} applied to the wrong values")),
            }
        }
        (op, _, _) => return stuck(format!("primitive {op} applied to the wrong values")),
    })
}

/// The value of a static's initializer: a literal, or an array literal of
/// literals, as the model's `termVal`.
fn term_val(t: &Term) -> Option<Val> {
    let lit = |t: &Term| match t {
        Term::Nat(n) => Some(Val::Int(Int::S(i128::from(*n)))),
        Term::BigNat(n) => u128::try_from(n).ok().map(|n| Val::Int(Int::from_u128(n))),
        Term::Bool(b) => Some(Val::Bool(*b)),
        _ => None,
    };
    if let Some(v) = lit(t) {
        return Some(v);
    }
    if let Term::Bytes(text) = t {
        return Some(Val::Arr(
            text.bytes()
                .map(|b| Val::Int(Int::S(i128::from(b))))
                .collect(),
        ));
    }
    let mut elems = Vec::new();
    let mut t = t;
    loop {
        match t {
            Term::Const(c) if c == "arr" => break,
            Term::App(f, e) => {
                elems.push(e.as_ref());
                t = f;
            }
            _ => return None,
        }
    }
    elems.reverse();
    let vs: Vec<Val> = elems.iter().copied().filter_map(lit).collect();
    // the model keeps an array only if all of its elements are literals
    (vs.len() == elems.len()).then_some(Val::Arr(vs))
}
