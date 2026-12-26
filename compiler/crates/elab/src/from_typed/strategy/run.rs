//! Running a logic fn on data, for a strategy (`logic.strategy.run`).
//!
//! A lazy evaluator of the kernel's terms, in place of the kernel's own
//! reduction, which substitutes and keeps types. Types and proofs are not
//! looked at, so what it computes proves nothing: it only has to return the
//! data that a strategy describes, and the kernel checks the proof made from
//! that.
//!
//! What it makes is kept in tables until the run ends, and what is still to
//! do is a list of frames. So neither a long run nor a deep one uses the
//! stack of the compiler, and both are bounded by the count of work.

use std::collections::HashMap;
use std::rc::Rc;

use num_bigint::BigUint;
use num_traits::Zero;
use proverb_core::chapter13::snaps::eliminates;
use proverb_core::proof_kernel::Term;

use super::opening::Constructors;

/// How much work one run may do: evaluation steps, and what its built-in
/// steps charge.
pub(super) const LIMIT: u64 = 4_000_000;

/// Why a run ended without a value.
#[derive(Debug)]
pub(super) enum Stop {
    /// It needs the value of this local, which is not known.
    Unknown(String),
    /// It is past [`LIMIT`].
    Limit,
    /// It reached this logic fn, whose body it may not read.
    Closed(String),
    /// Its proof is of another goal than the one it was given.
    Elsewhere,
    /// It met a value that its type rules out.
    Broken(&'static str),
}

pub(super) type R<T> = Result<T, Stop>;

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident),+ $(,)?) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub(super) struct $name(u32);

        impl $name {
            fn at(self) -> usize {
                self.0 as usize
            }

            fn of(at: usize) -> Self {
                $name(u32::try_from(at).expect("the work limit bounds every table"))
            }
        }
    )+};
}

ids! {
    /// A value that is computed when it is first needed.
    Thunk,
    /// The code of a term.
    Code,
    /// A constant of the logic.
    Global,
    /// A constructor at its fields.
    DataId,
    /// The variables in scope: the innermost, and those around it.
    Scope,
    /// A number.
    Number,
}

/// A part of [`Machine::lists`].
#[derive(Clone, Copy, Debug)]
pub(super) struct List {
    from: u32,
    len: u32,
}

#[derive(Clone, Copy)]
enum Op {
    Var(u32),
    Number(Number),
    /// A type or a proposition.
    Erased,
    Global(Global),
    App(Code, Code),
    Lam(Code),
    Let(Code, Code),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Value {
    Number(Number),
    Data(DataId),
    Fn(Code, Option<Scope>),
    /// A constant with too few arguments to compute.
    Partial(Global, List),
    Erased,
}

#[derive(Clone, Copy)]
enum Cell {
    Code(Code, Option<Scope>),
    /// A recursor at its parameters, motive and arms, on a value.
    Recur(Global, List, Thunk),
    /// A value of the host's.
    Host(u32),
    /// The variable of the proof's context with this number.
    Local(u32),
    Done(Value),
    Busy,
}

#[derive(Clone, Copy)]
pub(super) struct Data {
    pub constructor: Global,
    /// Without the type's parameters.
    pub fields: List,
    /// What the host made it for, where it did.
    pub host: Option<u32>,
}

struct Constant {
    name: String,
    /// What it is, once it is needed.
    kind: Option<Kind>,
}

#[derive(Clone)]
struct Kind {
    /// The arguments it needs before it computes.
    arity: usize,
    does: Does,
}

#[derive(Clone)]
enum Does {
    Value(Code),
    Construct {
        params: usize,
    },
    /// A recursor: how many arguments stand before its arms, and each
    /// constructor with which of its fields are recursive.
    Match {
        before: usize,
        arms: std::rc::Rc<[(Global, Vec<bool>)]>,
    },
    /// `Eq.rec`, which returns this argument.
    Return(usize),
    /// The field of the pair that is its last argument.
    Project(usize),
    Arithmetic(Arithmetic),
    /// A step of the host.
    Step,
    Nothing,
}

#[derive(Clone, Copy, PartialEq)]
enum Arithmetic {
    Succ,
    Pred,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Same,
    AtMost,
}

/// What is done with a value once there is one.
enum Frame {
    /// Keep it.
    Update(Thunk),
    /// Apply it.
    Arg(Thunk),
    /// Take its arm of this recursor.
    Match(Global, List),
    Project(usize),
    /// Compute with it, and with the second operand.
    First(Arithmetic, Option<Thunk>),
    Second(Arithmetic, Number),
    /// It is a part of the arguments of this step, and the rest is still to
    /// be evaluated.
    Step(Global, List, Vec<Thunk>),
}

enum Focus {
    Code(Code, Option<Scope>),
    Thunk(Thunk),
    Value(Value),
}

/// What a run needs of the proof it is for.
pub(super) trait Host {
    /// How many arguments the built-in step `name` takes, if it is one.
    fn step(&self, name: &str) -> Option<usize>;
    /// Run it. Every argument is evaluated, up to what the host made.
    fn call(&mut self, m: &mut Machine, name: &str, args: List) -> R<Value>;
    /// The value `id` of the host's.
    fn value(&mut self, m: &mut Machine, id: u32) -> R<Value>;
    /// The value of a variable of the proof's context, over that context.
    fn local(&mut self, id: u32) -> R<Term>;
    /// The body of a logic fn, or the value of another definition.
    fn body(&mut self, name: &str) -> R<Term>;
    fn constructors(&mut self, ty: &str) -> Option<Rc<Constructors>>;
}

#[derive(Default)]
pub(super) struct Machine {
    code: Vec<Op>,
    constants: Vec<Constant>,
    names: HashMap<String, Global>,
    cells: Vec<Cell>,
    scopes: Vec<(Thunk, Option<Scope>)>,
    data: Vec<Data>,
    lists: Vec<Thunk>,
    numbers: Vec<BigUint>,
    frames: Vec<Frame>,
    /// The host's data that a `match` took apart, by its first field. The
    /// arm of a `match` on a variable has the variable's value as the
    /// constructor at its fields, and this is the same value.
    opened: HashMap<Thunk, DataId>,
    work: u64,
}

impl Machine {
    // ---- making values ----

    pub fn charge(&mut self, work: u64) -> R<()> {
        self.work = self.work.saturating_add(work);
        if self.work > LIMIT {
            return Err(Stop::Limit);
        }
        Ok(())
    }

    fn cell(&mut self, cell: Cell) -> Thunk {
        self.cells.push(cell);
        Thunk::of(self.cells.len() - 1)
    }

    pub fn done(&mut self, v: Value) -> Thunk {
        self.cell(Cell::Done(v))
    }

    /// The host's value `id`, made when it is needed.
    pub fn later(&mut self, id: u32) -> Thunk {
        self.cell(Cell::Host(id))
    }

    pub fn number(&mut self, n: BigUint) -> Value {
        self.numbers.push(n);
        Value::Number(Number::of(self.numbers.len() - 1))
    }

    fn list(&mut self, of: impl IntoIterator<Item = Thunk>) -> List {
        let from = self.lists.len();
        self.lists.extend(of);
        List {
            from: Thunk::of(from).0,
            len: Thunk::of(self.lists.len() - from).0,
        }
    }

    /// The constructor `name` at `fields`, made by the host for `host`.
    pub fn data(&mut self, name: &str, fields: &[Thunk], host: Option<u32>) -> Value {
        let constructor = self.global(name);
        let fields = self.list(fields.iter().copied());
        self.data.push(Data {
            constructor,
            fields,
            host,
        });
        Value::Data(DataId::of(self.data.len() - 1))
    }

    pub fn boolean(&mut self, b: bool) -> Value {
        self.data(if b { "Bool.true" } else { "Bool.false" }, &[], None)
    }

    // ---- reading values ----

    pub fn items(&self, list: List) -> &[Thunk] {
        &self.lists[list.from as usize..][..list.len as usize]
    }

    /// The value of a thunk that is evaluated.
    fn value(&self, t: Thunk) -> R<Value> {
        match self.cells[t.at()] {
            Cell::Done(v) => Ok(v),
            _ => Err(Stop::Broken("a value that is not evaluated")),
        }
    }

    /// The constructor's name, the fields and what the host made it for.
    pub fn read_data(&self, t: Thunk) -> R<(&str, &[Thunk], Option<u32>)> {
        let Value::Data(d) = self.value(t)? else {
            return Err(Stop::Broken("a value that is not data"));
        };
        let d = self.data[d.at()];
        let name = &self.constants[d.constructor.at()].name;
        Ok((name, self.items(d.fields), d.host))
    }

    pub fn read_number(&self, t: Thunk) -> R<&BigUint> {
        match self.value(t)? {
            Value::Number(n) => Ok(&self.numbers[n.at()]),
            _ => Err(Stop::Broken("a value that is not a number")),
        }
    }

    // ---- code ----

    fn global(&mut self, name: &str) -> Global {
        if let Some(g) = self.names.get(name) {
            return *g;
        }
        self.constants.push(Constant {
            name: name.to_string(),
            kind: None,
        });
        let g = Global::of(self.constants.len() - 1);
        self.names.insert(name.to_string(), g);
        g
    }

    fn compile(&mut self, t: &Term) -> R<Code> {
        let op = match t {
            Term::Sort { .. } | Term::Pi { .. } => Op::Erased,
            Term::Bound { index } => Op::Var(*index),
            Term::Constant { name, .. } if name == "Nat.zero" => {
                self.numbers.push(BigUint::zero());
                Op::Number(Number::of(self.numbers.len() - 1))
            }
            Term::Constant { name, .. } => Op::Global(self.global(name)),
            Term::App { r#fn, arg } => Op::App(self.compile(r#fn)?, self.compile(arg)?),
            Term::Lam { body, .. } => Op::Lam(self.compile(body)?),
            Term::LetE { value, body, .. } => Op::Let(self.compile(value)?, self.compile(body)?),
            Term::Nat { value } => {
                let n = value.parse().map_err(|_| Stop::Broken("a numeral"))?;
                self.numbers.push(n);
                Op::Number(Number::of(self.numbers.len() - 1))
            }
        };
        self.charge(1)?;
        self.code.push(op);
        Ok(Code::of(self.code.len() - 1))
    }

    /// What the constant `g` does.
    fn kind(&mut self, host: &mut dyn Host, g: Global) -> R<Kind> {
        if let Some(kind) = &self.constants[g.at()].kind {
            return Ok(kind.clone());
        }
        let name = self.constants[g.at()].name.clone();
        let kind = match host.step(&name) {
            Some(arity) => Kind {
                arity,
                does: Does::Step,
            },
            None => self.declared(host, &name)?,
        };
        self.constants[g.at()].kind = Some(kind.clone());
        Ok(kind)
    }

    fn declared(&mut self, host: &mut dyn Host, name: &str) -> R<Kind> {
        let kind = |arity, does| Ok(Kind { arity, does });
        let arithmetic = |arity, op| kind(arity, Does::Arithmetic(op));
        match name {
            "Nat.succ" => return arithmetic(1, Arithmetic::Succ),
            "Nat.pred" => return arithmetic(1, Arithmetic::Pred),
            "Nat.add" => return arithmetic(2, Arithmetic::Add),
            "Nat.sub" => return arithmetic(2, Arithmetic::Sub),
            "Nat.mul" => return arithmetic(2, Arithmetic::Mul),
            "Nat.div" => return arithmetic(2, Arithmetic::Div),
            "Nat.mod" => return arithmetic(2, Arithmetic::Mod),
            "Nat.land" => return arithmetic(2, Arithmetic::And),
            "Nat.lor" => return arithmetic(2, Arithmetic::Or),
            "Nat.xor" => return arithmetic(2, Arithmetic::Xor),
            "Nat.beq" => return arithmetic(2, Arithmetic::Same),
            "Nat.ble" => return arithmetic(2, Arithmetic::AtMost),
            "Eq.rec" => return kind(6, Does::Return(3)),
            "PSigma.mk" => return kind(4, Does::Construct { params: 2 }),
            "PSigma.fst" => return kind(3, Does::Project(0)),
            "PSigma.snd" => return kind(3, Does::Project(1)),
            "Nat" | "Bool" | "Int" | "Eq" | "True" | "False" | "And" | "Or" | "Nat.le"
            | "PSigma" | "PUnit" => return kind(0, Does::Nothing),
            _ => {}
        }
        if let Some((ty, last)) = name.rsplit_once('.')
            && let Some(of) = built_in(ty).map(Rc::new).or_else(|| host.constructors(ty))
        {
            let recursor = last == "rec";
            if recursor || eliminates(name).is_some() {
                let before = of.params + 1;
                let arms: Vec<_> = of
                    .each
                    .iter()
                    .map(|(name, fields)| {
                        let own = fields.iter().map(|own| recursor && *own);
                        (self.global(name), own.collect())
                    })
                    .collect();
                let arity = before + arms.len() + 1;
                let arms = arms.into();
                return kind(arity, Does::Match { before, arms });
            }
            if let Some((_, fields)) = of.each.iter().find(|(c, _)| c == name) {
                let params = of.params;
                return kind(params + fields.len(), Does::Construct { params });
            }
        }
        if host.constructors(name).is_some() {
            return kind(0, Does::Nothing);
        }
        let body = host.body(name)?;
        let body = self.compile(&body)?;
        kind(0, Does::Value(body))
    }

    /// `code` for later. A variable is what it stands for.
    fn delay(&mut self, code: Code, scope: Option<Scope>) -> Thunk {
        match self.code[code.at()] {
            Op::Var(i) => self.variable(scope, i),
            _ => self.cell(Cell::Code(code, scope)),
        }
    }

    fn variable(&self, mut scope: Option<Scope>, i: u32) -> Thunk {
        for _ in 0..i {
            scope = scope.and_then(|s| self.scopes[s.at()].1);
        }
        self.scopes[scope.expect("a term over its scope").at()].0
    }

    fn bind(&mut self, value: Thunk, scope: Option<Scope>) -> Option<Scope> {
        self.scopes.push((value, scope));
        Some(Scope::of(self.scopes.len() - 1))
    }

    // ---- running ----

    /// The value of `t`, a term over the `locals` variables of the proof's
    /// context, at `arg`: all of it, up to what the host made.
    pub fn run(&mut self, host: &mut dyn Host, t: &Term, locals: u32, arg: Value) -> R<Thunk> {
        let code = self.compile(t)?;
        let scope = self.context(locals);
        let arg = self.done(arg);
        self.frames.push(Frame::Arg(arg));
        let v = self.eval(host, Focus::Code(code, scope))?;
        let found = self.done(v);
        let mut todo = vec![found];
        while let Some(t) = todo.pop() {
            if let Value::Data(d) = self.eval(host, Focus::Thunk(t))? {
                let d = self.data[d.at()];
                if d.host.is_none() {
                    todo.extend(self.items(d.fields));
                }
            }
        }
        Ok(found)
    }

    fn context(&mut self, locals: u32) -> Option<Scope> {
        (0..locals).fold(None, |scope, i| {
            let local = self.cell(Cell::Local(i));
            self.bind(local, scope)
        })
    }

    fn eval(&mut self, host: &mut dyn Host, mut focus: Focus) -> R<Value> {
        loop {
            self.charge(1)?;
            focus = match focus {
                Focus::Code(code, scope) => match self.code[code.at()] {
                    Op::App(f, a) => {
                        let a = self.delay(a, scope);
                        self.frames.push(Frame::Arg(a));
                        Focus::Code(f, scope)
                    }
                    Op::Lam(body) => Focus::Value(Value::Fn(body, scope)),
                    Op::Let(value, body) => {
                        let value = self.delay(value, scope);
                        Focus::Code(body, self.bind(value, scope))
                    }
                    Op::Var(i) => Focus::Thunk(self.variable(scope, i)),
                    Op::Number(n) => Focus::Value(Value::Number(n)),
                    Op::Erased => Focus::Value(Value::Erased),
                    Op::Global(g) => {
                        let none = self.list([]);
                        self.enter(host, g, none)?
                    }
                },
                Focus::Thunk(t) => self.force(host, t)?,
                Focus::Value(v) => match self.frames.pop() {
                    None => return Ok(v),
                    Some(frame) => self.resume(host, frame, v)?,
                },
            }
        }
    }

    fn force(&mut self, host: &mut dyn Host, t: Thunk) -> R<Focus> {
        let cell = self.cells[t.at()];
        if let Cell::Done(v) = cell {
            return Ok(Focus::Value(v));
        }
        self.cells[t.at()] = Cell::Busy;
        self.frames.push(Frame::Update(t));
        match cell {
            Cell::Code(code, scope) => Ok(Focus::Code(code, scope)),
            Cell::Recur(g, args, on) => {
                let args = self.with(args, on);
                self.enter(host, g, args)
            }
            Cell::Host(id) => Ok(Focus::Value(host.value(self, id)?)),
            Cell::Local(i) => {
                let value = host.local(i)?;
                let code = self.compile(&value)?;
                let scope = self.context(i);
                Ok(Focus::Code(code, scope))
            }
            Cell::Done(_) | Cell::Busy => Err(Stop::Broken("a value that needs itself")),
        }
    }

    /// `list` and then `t`.
    fn with(&mut self, list: List, t: Thunk) -> List {
        let mut items = self.items(list).to_vec();
        items.push(t);
        self.list(items)
    }

    /// The constant `g` at `args` and the arguments that wait.
    fn enter(&mut self, host: &mut dyn Host, g: Global, mut args: List) -> R<Focus> {
        let Kind { arity, does } = self.kind(host, g)?;
        if matches!(does, Does::Nothing) {
            return Ok(Focus::Value(Value::Erased));
        }
        while (args.len as usize) < arity {
            let Some(Frame::Arg(a)) = self.frames.last() else {
                return Ok(Focus::Value(Value::Partial(g, args)));
            };
            let a = *a;
            self.frames.pop();
            args = self.with(args, a);
        }
        let arg = |m: &Self, i: usize| m.items(args)[i];
        Ok(match does {
            Does::Value(code) => Focus::Code(code, None),
            Does::Construct { params } => {
                let fields = self.items(args)[params..].to_vec();
                Focus::Value(self.construct(g, fields))
            }
            Does::Match { .. } => {
                self.frames.push(Frame::Match(g, args));
                Focus::Thunk(arg(self, arity - 1))
            }
            Does::Return(i) => Focus::Thunk(arg(self, i)),
            Does::Project(i) => {
                self.frames.push(Frame::Project(i));
                Focus::Thunk(arg(self, arity - 1))
            }
            Does::Arithmetic(op) => {
                let second = (arity == 2).then(|| arg(self, 1));
                self.frames.push(Frame::First(op, second));
                Focus::Thunk(arg(self, 0))
            }
            Does::Step => {
                let todo = self.items(args).iter().rev().copied().collect();
                self.step(host, g, args, todo)?
            }
            Does::Nothing => Focus::Value(Value::Erased),
        })
    }

    fn construct(&mut self, constructor: Global, fields: Vec<Thunk>) -> Value {
        if let Some(d) = fields.first().and_then(|t| self.opened.get(t))
            && self.data[d.at()].constructor == constructor
            && self.items(self.data[d.at()].fields) == fields
        {
            return Value::Data(*d);
        }
        let fields = self.list(fields);
        self.data.push(Data {
            constructor,
            fields,
            host: None,
        });
        Value::Data(DataId::of(self.data.len() - 1))
    }

    /// The step `g` once `todo` is evaluated.
    fn step(
        &mut self,
        host: &mut dyn Host,
        g: Global,
        args: List,
        mut todo: Vec<Thunk>,
    ) -> R<Focus> {
        if let Some(next) = todo.pop() {
            self.frames.push(Frame::Step(g, args, todo));
            return Ok(Focus::Thunk(next));
        }
        let name = self.constants[g.at()].name.clone();
        Ok(Focus::Value(host.call(self, &name, args)?))
    }

    /// Go on with the value `v` where `frame` waits for it.
    fn resume(&mut self, host: &mut dyn Host, frame: Frame, v: Value) -> R<Focus> {
        Ok(match frame {
            Frame::Update(t) => {
                self.cells[t.at()] = Cell::Done(v);
                Focus::Value(v)
            }
            Frame::Arg(a) => match v {
                Value::Fn(body, scope) => Focus::Code(body, self.bind(a, scope)),
                Value::Partial(g, args) => {
                    self.frames.push(Frame::Arg(a));
                    self.enter(host, g, args)?
                }
                Value::Erased => Focus::Value(Value::Erased),
                Value::Number(_) | Value::Data(_) => {
                    return Err(Stop::Broken("a value applied as a function"));
                }
            },
            Frame::Match(g, args) => self.arm(host, g, args, v)?,
            Frame::Project(i) => {
                let Value::Data(d) = v else {
                    return Err(Stop::Broken("a part of a value that has none"));
                };
                Focus::Thunk(self.items(self.data[d.at()].fields)[i])
            }
            Frame::First(op, second) => {
                let Value::Number(n) = v else {
                    return Err(Stop::Broken("arithmetic on a value that is no number"));
                };
                match second {
                    Some(second) => {
                        self.frames.push(Frame::Second(op, n));
                        Focus::Thunk(second)
                    }
                    None => Focus::Value(self.compute(op, n, n)?),
                }
            }
            Frame::Second(op, first) => {
                let Value::Number(n) = v else {
                    return Err(Stop::Broken("arithmetic on a value that is no number"));
                };
                Focus::Value(self.compute(op, first, n)?)
            }
            Frame::Step(g, args, mut todo) => {
                if let Value::Data(d) = v {
                    let d = self.data[d.at()];
                    if d.host.is_none() {
                        todo.extend(self.items(d.fields).iter().rev());
                    }
                }
                self.step(host, g, args, todo)?
            }
        })
    }

    /// The arm of the recursor `g` for the value `v`, at its fields and at
    /// the recursor on each recursive one.
    fn arm(&mut self, host: &mut dyn Host, g: Global, args: List, v: Value) -> R<Focus> {
        let Does::Match { before, arms } = self.kind(host, g)?.does else {
            return Err(Stop::Broken("a `match` that is none"));
        };
        let (arm, fields) = match v {
            Value::Number(n) if self.numbers[n.at()].is_zero() => (0, vec![]),
            Value::Number(n) => {
                let before = &self.numbers[n.at()] - 1u32;
                let before = self.number(before);
                (1, vec![self.done(before)])
            }
            Value::Data(id) => {
                let d = self.data[id.at()];
                let Some(arm) = arms.iter().position(|(c, _)| *c == d.constructor) else {
                    return Err(Stop::Broken("a `match` on a value of another type"));
                };
                let fields = self.items(d.fields).to_vec();
                if d.host.is_some()
                    && let Some(first) = fields.first()
                {
                    self.opened.insert(*first, id);
                }
                (arm, fields)
            }
            _ => return Err(Stop::Broken("a `match` on a value it cannot read")),
        };
        let above = List {
            len: args.len - 1,
            ..args
        };
        let mut waiting = fields.clone();
        for (recursive, field) in arms[arm].1.iter().zip(fields) {
            if *recursive {
                waiting.push(self.cell(Cell::Recur(g, above, field)));
            }
        }
        let waiting = waiting.into_iter().rev();
        self.frames.extend(waiting.map(Frame::Arg));
        Ok(Focus::Thunk(self.items(args)[before + arm]))
    }

    fn compute(&mut self, op: Arithmetic, a: Number, b: Number) -> R<Value> {
        let size = |n: Number| self.numbers[n.at()].bits() / 64 + 1;
        let work = match op {
            Arithmetic::Mul | Arithmetic::Div | Arithmetic::Mod => size(a).saturating_mul(size(b)),
            _ => size(a) + size(b),
        };
        self.charge(work)?;
        let (a, b) = (&self.numbers[a.at()], &self.numbers[b.at()]);
        let n = match op {
            Arithmetic::Same | Arithmetic::AtMost => {
                let holds = if op == Arithmetic::Same {
                    a == b
                } else {
                    a <= b
                };
                return Ok(self.boolean(holds));
            }
            Arithmetic::Succ => a + 1u32,
            Arithmetic::Pred if a.is_zero() => BigUint::zero(),
            Arithmetic::Pred => a - 1u32,
            Arithmetic::Add => a + b,
            Arithmetic::Sub if a <= b => BigUint::zero(),
            Arithmetic::Sub => a - b,
            Arithmetic::Mul => a * b,
            // as the logic defines them at zero
            Arithmetic::Div if b.is_zero() => BigUint::zero(),
            Arithmetic::Div => a / b,
            Arithmetic::Mod if b.is_zero() => a.clone(),
            Arithmetic::Mod => a % b,
            Arithmetic::And => a & b,
            Arithmetic::Or => a | b,
            Arithmetic::Xor => a ^ b,
        };
        Ok(self.number(n))
    }
}

/// The constructors of the types that the kernel has of its own.
fn built_in(ty: &str) -> Option<Constructors> {
    let each: &[(&str, &[bool])] = match ty {
        "Bool" => &[("Bool.false", &[]), ("Bool.true", &[])],
        "Nat" => &[("Nat.zero", &[]), ("Nat.succ", &[true])],
        "Int" => &[("Int.ofNat", &[false]), ("Int.negSucc", &[false])],
        _ => return None,
    };
    let each = each.iter();
    Some(Constructors {
        params: 0,
        each: each.map(|(c, f)| (c.to_string(), f.to_vec())).collect(),
    })
}
