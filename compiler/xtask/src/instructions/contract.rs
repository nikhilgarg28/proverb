//! What a contract of `foundation::arch` says of numbers: it is read from the
//! source and computed, with no part of the compiler but the parser.

use proverb_syntax::{Kind, Node, Tree};
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// An integer of fewer than 128 bits and a sign. An operation whose result has
/// more is an error, never a wrong number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Num {
    negative: bool,
    size: u128,
}

impl Num {
    pub fn new(size: u128) -> Self {
        Num {
            negative: false,
            size,
        }
    }

    fn signed(negative: bool, size: u128) -> Self {
        Num {
            negative: negative && size != 0,
            size,
        }
    }

    fn natural(self) -> Result<u128, String> {
        match self.negative {
            true => Err(format!("-{} where a `Nat` stands", self.size)),
            false => Ok(self.size),
        }
    }

    fn add(self, b: Num) -> Option<Num> {
        if self.negative == b.negative {
            return Some(Num::signed(self.negative, self.size.checked_add(b.size)?));
        }
        Some(match self.size >= b.size {
            true => Num::signed(self.negative, self.size - b.size),
            false => Num::signed(b.negative, b.size - self.size),
        })
    }

    fn minus(self) -> Num {
        Num::signed(!self.negative, self.size)
    }

    fn compare(self, b: Num) -> Ordering {
        match (self.negative, b.negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => self.size.cmp(&b.size),
            (true, true) => b.size.cmp(&self.size),
        }
    }
}

impl std::fmt::Display for Num {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let sign = if self.negative { "-" } else { "" };
        write!(f, "{sign}{}", self.size)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Num(Num),
    Bool(bool),
    /// A constructor with what it holds, by its name alone: `Set(3)`, `Unset`,
    /// `Memory(16)`.
    Made(String, Vec<Value>),
}

impl Value {
    pub fn number(n: u128) -> Self {
        Value::Num(Num::new(n))
    }

    pub fn set(v: Value) -> Self {
        Value::Made("Set".to_string(), vec![v])
    }

    pub fn unset() -> Self {
        Value::Made("Unset".to_string(), vec![])
    }

    fn num(self) -> Result<Num, String> {
        match self {
            Value::Num(n) => Ok(n),
            v => Err(format!("{v} is no number")),
        }
    }

    fn truth(self) -> Result<bool, String> {
        match self {
            Value::Bool(b) => Ok(b),
            v => Err(format!("{v} is neither true nor false")),
        }
    }
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Value::Num(n) => write!(f, "{n}"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Made(name, held) => {
                f.write_str(name)?;
                held.iter().try_for_each(|v| write!(f, "({v})"))
            }
        }
    }
}

/// A file of declarations, with the logic fns that contracts call.
pub struct Source {
    pub text: String,
    pub tree: Tree,
}

impl Source {
    pub fn new(text: String) -> Result<Self, String> {
        let parsed = proverb_syntax::parse_module(&text);
        match parsed.diags.first() {
            Some(d) => Err(d.message.clone()),
            None => Ok(Source {
                text,
                tree: parsed.tree,
            }),
        }
    }

    /// The functions of the file, by name.
    pub fn functions(&self) -> BTreeMap<&str, Node<'_>> {
        let functions = self.tree.all().filter(|n| n.kind() == Kind::FnItem);
        functions
            .filter_map(|f| Some((f.child(Kind::Ident)?.text(&self.text), f)))
            .collect()
    }
}

/// The names in scope: a parameter before the instruction, after it
/// (`final!`), and how it stands (`operand!`).
#[derive(Default, Clone)]
pub struct Scope<'a> {
    pub before: BTreeMap<&'a str, Value>,
    pub after: BTreeMap<&'a str, Value>,
    pub operands: BTreeMap<&'a str, Value>,
}

/// A logic fn with the text that it is written in.
type Logic<'a> = BTreeMap<&'a str, (&'a str, Node<'a>)>;

/// The logic fns that contracts may call.
pub struct Contracts<'a> {
    functions: Logic<'a>,
}

impl<'a> Contracts<'a> {
    pub fn new(sources: &[&'a Source]) -> Self {
        let functions = sources.iter().flat_map(|s| {
            let of = s.functions().into_iter();
            of.map(|(name, f)| (name, (&s.text[..], f)))
        });
        Contracts {
            functions: functions.collect(),
        }
    }

    /// What the expression `e` of `text` is in `scope`.
    pub fn value(&self, text: &'a str, e: Node<'a>, scope: &Scope<'a>) -> Result<Value, String> {
        let value = |e: Node<'a>| self.value(text, e, scope);
        let named = |names: &BTreeMap<&'a str, Value>, e: Node<'a>| {
            let name = last_name(text, e);
            let known = names.get(name).cloned();
            known.ok_or_else(|| format!("nothing is known of `{name}` here"))
        };
        match e.kind() {
            Kind::ParenExpr | Kind::UnfoldExpr | Kind::DecideExpr | Kind::ExprStmt => {
                value(part(text, e, 0)?)
            }
            Kind::Block => value(part(text, e, 0)?),
            Kind::Lit => match e.text(text) {
                "true" => Ok(Value::Bool(true)),
                "false" => Ok(Value::Bool(false)),
                n => {
                    let n = n.replace('_', "").parse();
                    n.map(Value::number).map_err(|e| e.to_string())
                }
            },
            Kind::PathExpr => match last_name(text, e) {
                "Unset" => Ok(Value::unset()),
                _ => named(&scope.before, e),
            },
            Kind::FinalExpr => named(&scope.after, part(text, e, 0)?),
            Kind::OperandExpr => named(&scope.operands, part(text, e, 0)?),
            Kind::PrefixExpr => {
                let v = value(part(text, e, 0)?)?;
                match e.children().next().map(Node::kind) {
                    Some(Kind::Bang) => Ok(Value::Bool(!v.truth()?)),
                    Some(Kind::Minus) => Ok(Value::Num(v.num()?.minus())),
                    _ => Err(format!("no meaning is known of `{}`", e.text(text))),
                }
            }
            Kind::MethodCall => {
                let of = value(part(text, e, 0)?)?;
                let name = e.child(Kind::Ident).map_or("", |n| n.text(text));
                method(of, name).ok_or_else(|| format!("no method `{name}` is known"))?
            }
            Kind::CallExpr => {
                let args = e.child(Kind::Args).ok_or("a call has arguments")?;
                let args = args.children().filter(|a| !a.is_token()).map(value);
                self.call(
                    last_name(text, part(text, e, 0)?),
                    args.collect::<Result<_, _>>()?,
                )
            }
            Kind::MatchesExpr => {
                let v = value(part(text, e, 0)?)?;
                Ok(Value::Bool(bind(
                    text,
                    part(text, e, 1)?,
                    &v,
                    &mut scope.clone(),
                )?))
            }
            Kind::MatchExpr => {
                let v = value(part(text, e, 0)?)?;
                for arm in e.children().filter(|c| c.kind() == Kind::MatchArm) {
                    let mut scope = scope.clone();
                    if bind(text, part(text, arm, 0)?, &v, &mut scope)? {
                        return self.value(text, part(text, arm, 1)?, &scope);
                    }
                }
                Err(format!("no arm matches {v}"))
            }
            Kind::IfExpr => match value(part(text, e, 0)?)?.truth()? {
                true => value(part(text, e, 1)?),
                false => value(part(text, e, 2)?),
            },
            Kind::BinExpr => {
                let (a, b) = (part(text, e, 0)?, part(text, e, 1)?);
                let op = e.children().filter(|c| c.is_token());
                let op: String = op.map(|t| t.text(text)).collect();
                // the right side is computed only where the left decides nothing
                match (&op[..], value(a)?) {
                    ("&&", a) => Ok(Value::Bool(a.truth()? && value(b)?.truth()?)),
                    ("||", a) => Ok(Value::Bool(a.truth()? || value(b)?.truth()?)),
                    ("==>", a) => Ok(Value::Bool(!a.truth()? || value(b)?.truth()?)),
                    (op, a) => binary(op, a, value(b)?),
                }
            }
            kind => Err(format!(
                "no meaning is known of `{}` ({})",
                e.text(text),
                kind.name()
            )),
        }
    }

    fn call(&self, name: &str, mut args: Vec<Value>) -> Result<Value, String> {
        if name.starts_with(char::is_uppercase) {
            return Ok(Value::Made(name.to_string(), args));
        }
        if let Some((text, f)) = self.functions.get(name)
            && let Some(body) = f.child(Kind::Block)
        {
            let params = f.child(Kind::Params).ok_or("a function has parameters")?;
            let params = params.children().filter(|p| p.kind() == Kind::Param);
            let names = params.filter_map(|p| Some(p.child(Kind::Ident)?.text(&**text)));
            let scope = Scope {
                before: names.zip(args).collect(),
                ..Scope::default()
            };
            return self.value(text, body, &scope);
        }
        // of `foundation::logical`, whose bodies recurse
        let numbers = args.drain(..).map(|a| a.num()?.natural());
        let numbers = numbers.collect::<Result<Vec<_>, String>>()?;
        let n = match (name, &numbers[..]) {
            ("pow", &[a, n]) => a.checked_pow(u32::try_from(n).map_err(|e| e.to_string())?),
            ("pred", &[a]) => Some(a.saturating_sub(1)),
            ("bit_and", &[a, b]) => Some(a & b),
            ("bit_or", &[a, b]) => Some(a | b),
            ("bit_xor", &[a, b]) => Some(a ^ b),
            ("bit", &[a, n]) if n < 128 => return Ok(Value::Bool(a >> n & 1 == 1)),
            ("count_finite", &[a, w]) if w < 128 => Some((a & ((1 << w) - 1)).count_ones().into()),
            ("bit_not", &[a, w]) if w < 128 => Some(!a & ((1 << w) - 1)),
            _ => return Err(format!("nothing is known of `{name}`")),
        };
        n.map(Value::number)
            .ok_or_else(|| "a number is too large".to_string())
    }
}

/// The expression or pattern number `n` in `e`.
fn part<'a>(text: &str, e: Node<'a>, n: usize) -> Result<Node<'a>, String> {
    let part = e.children().filter(|c| !c.is_token()).nth(n);
    part.ok_or_else(|| format!("`{}` has no part {n}", e.text(text)))
}

fn last_name<'a>(text: &'a str, path: Node<'a>) -> &'a str {
    let full = path.text(text);
    full.rsplit("::").next().unwrap_or(full)
}

/// Whether `v` matches the pattern `p`, whose names go into `scope`.
fn bind<'a>(text: &'a str, p: Node<'a>, v: &Value, scope: &mut Scope<'a>) -> Result<bool, String> {
    match p.kind() {
        Kind::WildPat => Ok(true),
        Kind::IdentPat => {
            scope.before.insert(p.text(text), v.clone());
            Ok(true)
        }
        Kind::PathPat => Ok(matches!(v, Value::Made(name, _) if name == last_name(text, p))),
        Kind::TupleStructPat => {
            let names = p.children().filter(|c| c.kind() == Kind::Ident);
            let name = names.last().map_or("", |n| n.text(text));
            let Value::Made(made, held) = v else {
                return Ok(false);
            };
            if made != name {
                return Ok(false);
            }
            for (p, v) in p.children().filter(|c| !c.is_token()).zip(held) {
                if !bind(text, p, v, scope)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Err(format!(
            "no meaning is known of the pattern `{}`",
            p.text(text)
        )),
    }
}

/// The methods of registers, flags and addresses. What an `Unset` one holds is
/// nothing that a contract may rely on, so it is a number that no test chose.
fn method(of: Value, name: &str) -> Option<Result<Value, String>> {
    let held = match of {
        Value::Made(made, held) if made == "Set" => held.into_iter().next()?,
        Value::Made(..) => Value::number(0x5bd1_e995_1b87_3593),
        v => v,
    };
    let low = |bits: u32| {
        Some(
            held.clone()
                .num()
                .map(|n| Value::number(n.size % (1 << bits))),
        )
    };
    match name {
        "get" | "u64" => Some(Ok(held)),
        "u32" => low(32),
        "u16" => low(16),
        "u8" => low(8),
        _ => None,
    }
}

fn binary(op: &str, a: Value, b: Value) -> Result<Value, String> {
    match op {
        "===" | "==" | "<==>" => return Ok(Value::Bool(a == b)),
        "!==" | "!=" => return Ok(Value::Bool(a != b)),
        _ => {}
    }
    let (a, b) = (a.num()?, b.num()?);
    let truth = match op {
        "<" => Some(a.compare(b).is_lt()),
        "<=" => Some(a.compare(b).is_le()),
        ">" => Some(a.compare(b).is_gt()),
        ">=" => Some(a.compare(b).is_ge()),
        _ => None,
    };
    if let Some(truth) = truth {
        return Ok(Value::Bool(truth));
    }
    let n = match op {
        "+" => a.add(b),
        "-" => a.add(b.minus()),
        "*" => {
            let size = a.size.checked_mul(b.size);
            size.map(|size| Num::signed(a.negative != b.negative, size))
        }
        "/" => a.natural()?.checked_div(b.natural()?).map(Num::new),
        "%" => a.natural()?.checked_rem(b.natural()?).map(Num::new),
        "&" => Some(Num::new(a.natural()? & b.natural()?)),
        "|" => Some(Num::new(a.natural()? | b.natural()?)),
        "^" => Some(Num::new(a.natural()? ^ b.natural()?)),
        _ => return Err(format!("no meaning is known of `{op}`")),
    };
    n.map(Value::Num)
        .ok_or_else(|| format!("`{a} {op} {b}` is no number of 128 bits"))
}
