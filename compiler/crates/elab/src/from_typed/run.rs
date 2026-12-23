//! Spike: running a logic fn on data, for a strategy written in Proverb.
//!
//! A lazy evaluator of the kernel's terms with an environment, in place of
//! the kernel's own reduction, which substitutes and keeps types. Types and
//! proofs are not looked at, so what it computes proves nothing: it only
//! has to return the data a strategy describes, and the kernel checks the
//! proof made from that.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::{Inductive, Term};

use c::TmTree as Tm;

/// Why a run stopped with no result.
pub(super) struct Stop(pub String);
pub(super) type R<T> = Result<T, Stop>;

pub(super) fn stop<T>(why: impl Into<String>) -> R<T> {
    Err(Stop(why.into()))
}

pub(super) enum Code {
    Var(u32),
    Nat(u128),
    /// A type or a proposition, never looked at.
    Erased,
    Name(String),
    App(Rc<Code>, Rc<Code>),
    Lam(Rc<Code>),
    Let(Rc<Code>, Rc<Code>),
}

pub(super) struct Node {
    value: Thunk,
    up: Env,
}
pub(super) type Env = Option<Rc<Node>>;

pub(super) enum Lazy {
    Code(Rc<Code>, Env),
    /// A recursor at its parameters, motives and arms, on a value.
    Rec(Rc<Global>, Rc<Vec<Thunk>>, Thunk),
    /// A term of the program as data, made one layer at a time.
    Quoted(Rc<Tm>),
    Done(Val),
    Busy,
}
pub(super) type Thunk = Rc<RefCell<Lazy>>;

#[derive(Clone)]
pub(super) enum Val {
    Nat(u128),
    Data(Rc<Data>),
    Fun(Rc<Code>, Env),
    Part(Rc<Global>, Rc<Vec<Thunk>>),
    Erased,
}

/// A constructor and its fields, without the type's parameters.
pub(super) struct Data {
    pub ctor: String,
    pub fields: Vec<Thunk>,
    /// The term this is a layer of, when it was quoted.
    pub origin: Option<Rc<Tm>>,
}

pub(super) struct Global {
    name: String,
    /// Arguments it needs before it computes.
    arity: usize,
    kind: Kind,
}

enum Kind {
    Value(Rc<Code>),
    Ctor {
        params: usize,
    },
    Rec(Arms),
    /// `Eq.rec`: its one arm.
    Cast,
    Number(fn(u128, u128) -> Val),
    /// A step the compiler runs.
    Native,
    Type,
}

struct Arms {
    /// The parameters and the motive.
    before: usize,
    /// Each constructor and which of its fields are recursive.
    arms: Vec<(String, Vec<bool>)>,
}

/// What a run needs from the strategy's side: its built-in steps, and a
/// term's layer as data.
pub(super) trait Host {
    fn arity(&self, name: &str) -> Option<usize>;
    fn call(&mut self, m: &mut Machine, name: &str, args: &[Thunk]) -> R<Val>;
    fn layer(&mut self, t: &Rc<Tm>) -> Data;
    fn value(&mut self, name: &str) -> Option<Term>;
}

pub(super) struct Machine {
    globals: HashMap<String, Rc<Global>>,
    inductives: HashMap<String, Inductive>,
    /// The quoted layers a `match` took apart, by their first field: an arm
    /// that builds the same value again gets the layer, which still knows
    /// its term.
    opened: HashMap<*const RefCell<Lazy>, Rc<Data>>,
    pub steps: usize,
    depth: usize,
}

/// Steps one run may take, and calls inside calls.
const STEPS: usize = 20_000_000;
const DEPTH: usize = 20_000;

pub(super) fn done(v: Val) -> Thunk {
    Rc::new(RefCell::new(Lazy::Done(v)))
}

pub(super) fn quoted(t: Tm) -> Thunk {
    Rc::new(RefCell::new(Lazy::Quoted(Rc::new(t))))
}

pub(super) fn data(ctor: impl Into<String>, fields: Vec<Thunk>) -> Val {
    Val::Data(Rc::new(Data {
        ctor: ctor.into(),
        fields,
        origin: None,
    }))
}

pub(super) fn boolean(b: bool) -> Val {
    data(if b { "Bool.true" } else { "Bool.false" }, vec![])
}

fn code(t: &Term) -> Rc<Code> {
    Rc::new(match t {
        Term::Sort { .. } | Term::Pi { .. } => Code::Erased,
        Term::Bound { index } => Code::Var(*index),
        Term::Constant { name, .. } => Code::Name(name.clone()),
        Term::App { r#fn, arg } => Code::App(code(r#fn), code(arg)),
        Term::Lam { body, .. } => Code::Lam(code(body)),
        Term::LetE { value, body, .. } => Code::Let(code(value), code(body)),
        Term::Nat { value } => match value.parse() {
            Ok(n) => Code::Nat(n),
            Err(_) => Code::Erased,
        },
    })
}

/// The code of a term of the elaborator: closed, and in the forms a logic
/// fn is made of.
pub(super) fn code_of(t: &Tm) -> R<Rc<Code>> {
    Ok(Rc::new(match t {
        Tm::Sort { .. } | Tm::Pi { .. } | Tm::IsBool { .. } | Tm::ShapeTy { .. } => Code::Erased,
        Tm::Bound { i } => Code::Var(*i),
        Tm::Const { name, .. } => Code::Name(name.clone()),
        Tm::App { f, a } => Code::App(code_of(f)?, code_of(a)?),
        Tm::Lam { body, .. } => Code::Lam(code_of(body)?),
        Tm::LetE { value, body, .. } => Code::Let(code_of(value)?, code_of(body)?),
        Tm::Nat { n } => Code::Nat(n.parse().map_err(|_| Stop("a number too large".into()))?),
        Tm::Var { x } => return stop(format!("the strategy reads `{x}`, which is not data")),
        _ => return stop("a strategy of this form"),
    }))
}

fn head(mut t: &Term) -> Option<&str> {
    while let Term::App { r#fn, .. } = t {
        t = r#fn;
    }
    match t {
        Term::Constant { name, .. } => Some(name),
        _ => None,
    }
}

impl Machine {
    pub fn new(k: &c::kernel::Kernel<'_>) -> Self {
        let mut inductives: HashMap<String, Inductive> = HashMap::new();
        for i in k.inductives() {
            inductives.insert(i.name.clone(), i.clone());
        }
        Self {
            globals: HashMap::new(),
            inductives,
            opened: HashMap::new(),
            steps: 0,
            depth: 0,
        }
    }

    /// Each constructor of `ind` and which of its fields are recursive.
    fn arms(ind: &Inductive) -> Vec<(String, Vec<bool>)> {
        let fields = |t: &Term| {
            let (mut t, mut out, mut i) = (t, vec![], 0);
            while let Term::Pi { domain, body } = t {
                if i >= ind.params {
                    out.push(head(domain) == Some(&ind.name));
                }
                i += 1;
                t = body;
            }
            out
        };
        ind.ctors
            .iter()
            .map(|c| (c.name.clone(), fields(&c.r#type)))
            .collect()
    }

    fn global(&mut self, host: &mut dyn Host, name: &str) -> R<Rc<Global>> {
        if let Some(g) = self.globals.get(name) {
            return Ok(g.clone());
        }
        let (arity, kind) = if let Some(n) = host.arity(name) {
            (n, Kind::Native)
        } else {
            match name {
                "Bool.rec" => {
                    let arms = [("Bool.false", vec![]), ("Bool.true", vec![])];
                    let arms = arms.map(|(n, r)| (n.to_string(), r)).to_vec();
                    (4, Kind::Rec(Arms { before: 1, arms }))
                }
                "Nat.rec" => {
                    let arms = [("0", vec![]), ("+1", vec![true])];
                    let arms = arms.map(|(n, r)| (n.to_string(), r)).to_vec();
                    (4, Kind::Rec(Arms { before: 1, arms }))
                }
                "Int.rec" => {
                    let arms = [("Int.ofNat", vec![false]), ("Int.negSucc", vec![false])];
                    let arms = arms.map(|(n, r)| (n.to_string(), r)).to_vec();
                    (4, Kind::Rec(Arms { before: 1, arms }))
                }
                "Int.ofNat" | "Int.negSucc" => (1, Kind::Ctor { params: 0 }),
                "Eq.rec" => (6, Kind::Cast),
                "Bool.true" | "Bool.false" => (0, Kind::Ctor { params: 0 }),
                "Nat" | "Bool" | "Int" | "Eq" | "True" | "False" | "And" | "Or" | "PSigma" => {
                    (0, Kind::Type)
                }
                "Nat.succ" => (1, Kind::Number(|a, _| Val::Nat(a + 1))),
                "Nat.pred" => (1, Kind::Number(|a, _| Val::Nat(a.saturating_sub(1)))),
                "Nat.add" => (2, Kind::Number(|a, b| Val::Nat(a.saturating_add(b)))),
                "Nat.sub" => (2, Kind::Number(|a, b| Val::Nat(a.saturating_sub(b)))),
                "Nat.mul" => (2, Kind::Number(|a, b| Val::Nat(a.saturating_mul(b)))),
                "Nat.beq" => (2, Kind::Number(|a, b| boolean(a == b))),
                "Nat.ble" => (2, Kind::Number(|a, b| boolean(a <= b))),
                _ => self.declared(host, name)?,
            }
        };
        let g = Rc::new(Global {
            name: name.to_string(),
            arity,
            kind,
        });
        self.globals.insert(name.to_string(), g.clone());
        Ok(g)
    }

    fn declared(&mut self, host: &mut dyn Host, name: &str) -> R<(usize, Kind)> {
        if self.inductives.contains_key(name) {
            return Ok((0, Kind::Type));
        }
        if let Some((ty, last)) = name.rsplit_once('.')
            && let Some(ind) = self.inductives.get(ty)
        {
            let params = ind.params as usize;
            let arms = Self::arms(ind);
            if last == "rec" {
                let before = params + 1;
                return Ok((before + arms.len() + 1, Kind::Rec(Arms { before, arms })));
            }
            if let Some((_, fields)) = arms.iter().find(|(c, _)| c == name) {
                return Ok((params + fields.len(), Kind::Ctor { params }));
            }
        }
        match host.value(name) {
            Some(t) => Ok((0, Kind::Value(code(&t)))),
            None => stop(format!("`{name}` cannot be run")),
        }
    }

    pub fn force(&mut self, host: &mut dyn Host, t: &Thunk) -> R<Val> {
        if let Lazy::Done(v) = &*t.borrow() {
            return Ok(v.clone());
        }
        self.depth += 1;
        if self.depth > DEPTH {
            return stop("the strategy calls itself too deeply");
        }
        let was = std::mem::replace(&mut *t.borrow_mut(), Lazy::Busy);
        let v = match was {
            Lazy::Code(code, env) => self.run(host, code, env, vec![])?,
            Lazy::Rec(g, args, on) => {
                let mut stack = vec![on];
                stack.extend(args.iter().rev().cloned());
                self.enter(host, Val::Part(g, Rc::default()), stack)?
            }
            Lazy::Quoted(t) => Val::Data(Rc::new(host.layer(&t))),
            Lazy::Done(v) => v,
            Lazy::Busy => return stop("the strategy needs its own result"),
        };
        self.depth -= 1;
        *t.borrow_mut() = Lazy::Done(v.clone());
        Ok(v)
    }

    fn built(&self, ctor: &str, fields: &[Thunk]) -> Val {
        if let Some(first) = fields.first()
            && let Some(d) = self.opened.get(&Rc::as_ptr(first))
            && d.ctor == ctor
            && d.fields.iter().zip(fields).all(|(a, b)| Rc::ptr_eq(a, b))
        {
            return Val::Data(d.clone());
        }
        data(ctor, fields.to_vec())
    }

    /// `f` at the arguments on `stack`, the first on top.
    fn enter(&mut self, host: &mut dyn Host, f: Val, mut stack: Vec<Thunk>) -> R<Val> {
        match f {
            Val::Fun(body, env) if !stack.is_empty() => {
                let value = stack.pop().expect("not empty");
                let env = Some(Rc::new(Node { value, up: env }));
                self.run(host, body, env, stack)
            }
            Val::Part(g, have) => {
                stack.extend(have.iter().rev().cloned());
                self.run(host, Rc::new(Code::Name(g.name.clone())), None, stack)
            }
            Val::Erased => Ok(Val::Erased),
            v if stack.is_empty() => Ok(v),
            _ => stop("a value applied as a function"),
        }
    }

    /// The value of `code` at the arguments on `stack`, the first on top.
    pub fn run(
        &mut self,
        host: &mut dyn Host,
        mut code: Rc<Code>,
        mut env: Env,
        mut stack: Vec<Thunk>,
    ) -> R<Val> {
        loop {
            self.steps += 1;
            if self.steps > STEPS {
                return stop("the strategy took too many steps");
            }
            // what the head is: a value to go on with at the arguments
            let f = match &*code.clone() {
                Code::App(f, a) => {
                    stack.push(delay(a, &env));
                    code = f.clone();
                    continue;
                }
                Code::Lam(body) => {
                    let Some(value) = stack.pop() else {
                        return Ok(Val::Fun(body.clone(), env));
                    };
                    env = Some(Rc::new(Node { value, up: env }));
                    code = body.clone();
                    continue;
                }
                Code::Let(value, body) => {
                    let value = delay(value, &env);
                    env = Some(Rc::new(Node { value, up: env }));
                    code = body.clone();
                    continue;
                }
                Code::Nat(n) => Val::Nat(*n),
                Code::Erased => return Ok(Val::Erased),
                Code::Var(i) => {
                    let value = bound(&env, *i).clone();
                    self.force(host, &value)?
                }
                Code::Name(name) => {
                    let g = self.global(host, name)?;
                    if stack.len() < g.arity {
                        stack.reverse();
                        return Ok(Val::Part(g, Rc::new(stack)));
                    }
                    let args: Vec<Thunk> = stack.drain(stack.len() - g.arity..).rev().collect();
                    match &g.kind {
                        Kind::Type => return Ok(Val::Erased),
                        Kind::Value(value) => {
                            code = value.clone();
                            env = None;
                            continue;
                        }
                        Kind::Ctor { params } => self.built(name, &args[*params..]),
                        Kind::Cast => self.force(host, &args[3])?,
                        Kind::Native => host.call(self, name, &args)?,
                        Kind::Number(f) => {
                            let mut n = [0; 2];
                            for (n, a) in n.iter_mut().zip(&args) {
                                let Val::Nat(v) = self.force(host, a)? else {
                                    return stop("a number that is not one");
                                };
                                *n = v;
                            }
                            f(n[0], n[1])
                        }
                        Kind::Rec(r) => {
                            let major = args.last().expect("a recursor's value").clone();
                            let (arm, fields) = match self.force(host, &major)? {
                                Val::Nat(0) => (0, vec![]),
                                Val::Nat(n) => (1, vec![done(Val::Nat(n - 1))]),
                                Val::Data(d) => {
                                    let arm = r.arms.iter().position(|(c, _)| *c == d.ctor);
                                    let Some(arm) = arm else {
                                        return stop(format!("`{}` met `{}`", name, d.ctor));
                                    };
                                    if d.origin.is_some()
                                        && let Some(first) = d.fields.first()
                                    {
                                        self.opened.insert(Rc::as_ptr(first), d.clone());
                                    }
                                    (arm, d.fields.clone())
                                }
                                _ => return stop(format!("`{name}` of a value it cannot read")),
                            };
                            let before = Rc::new(args[..args.len() - 1].to_vec());
                            let again: Vec<Thunk> = r.arms[arm]
                                .1
                                .iter()
                                .zip(&fields)
                                .filter(|(recursive, _)| **recursive)
                                .map(|(_, x)| {
                                    let rec = Lazy::Rec(g.clone(), before.clone(), x.clone());
                                    Rc::new(RefCell::new(rec))
                                })
                                .collect();
                            stack.extend(again.into_iter().rev());
                            stack.extend(fields.into_iter().rev());
                            self.force(host, &args[r.before + arm])?
                        }
                    }
                }
            };
            if stack.is_empty() {
                return Ok(f);
            }
            match f {
                Val::Fun(body, up) => {
                    let value = stack.pop().expect("not empty");
                    env = Some(Rc::new(Node { value, up }));
                    code = body;
                }
                Val::Part(g, have) => {
                    stack.extend(have.iter().rev().cloned());
                    code = Rc::new(Code::Name(g.name.clone()));
                    env = None;
                }
                Val::Erased => return Ok(Val::Erased),
                _ => return stop("a value applied as a function"),
            }
        }
    }
}

/// `code` for later; a variable is what it is bound to.
fn delay(code: &Rc<Code>, env: &Env) -> Thunk {
    if let Code::Var(i) = **code {
        return bound(env, i).clone();
    }
    Rc::new(RefCell::new(Lazy::Code(code.clone(), env.clone())))
}

fn bound(mut env: &Env, i: u32) -> &Thunk {
    for _ in 0..i {
        env = &env.as_ref().expect("a closed term").up;
    }
    &env.as_ref().expect("a closed term").value
}
