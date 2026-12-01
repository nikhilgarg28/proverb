//! One function body to core statements (`elab.table`).
//!
//! An expression becomes the statements that compute it and an operand
//! for its value: a constant, or a copy or move of a place. A value with no
//! place of its own is put in a temporary, `_tN`, declared where it is
//! computed and ended with the block around it. A local of the source keeps
//! its name, with `_N` after it where an earlier local of the function has
//! the name.

use crate::Names;
use crate::codes::not_yet;
use proverb_core::{Arg, Arm, FnDecl, Operand, Param, Place, RVal, Stmt, Term, Ty as CTy};
use proverb_resolve::{Def, FileId, LocalKind, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};
use proverb_types::ty::{FastHasher, FastMap};
use proverb_types::{Body, Checked, FnId, FnSig, IntTy, Kind, Mode, Sigs, Ty, View};
use std::collections::HashSet;

type HashMap<K, V> = FastMap<K, V>;
type FastSet<K> = HashSet<K, std::hash::BuildHasherDefault<FastHasher>>;

type R<T> = Result<T, Box<Diagnostic>>;

/// A construct not elaborated yet, as an error of this module.
fn ny(at: Span, label: &str, what: &str) -> Box<Diagnostic> {
    Box::new(not_yet(at, label, what))
}

/// What is needed to turn a type into the core's.
pub(crate) struct Types<'a> {
    pub sigs: &'a Sigs,
    pub names: &'a Names,
    pub local: Option<&'a proverb_types::ty::Interner>,
}

impl Types<'_> {
    fn kind(&self, t: Ty) -> Kind {
        match self.local {
            Some(local) => View {
                global: &self.sigs.interner,
                local,
            }
            .kind(t),
            None => self.sigs.interner.global_kind(t),
        }
    }

    fn list_empty(&self, l: proverb_types::List) -> bool {
        match self.local {
            Some(local) => View {
                global: &self.sigs.interner,
                local,
            }
            .list(l)
            .is_empty(),
            None => self.sigs.interner.global_list(l).is_empty(),
        }
    }

    /// The core's type for a type, if the slice covers it.
    pub fn core_ty(&self, t: Ty) -> Option<CTy> {
        match self.kind(t) {
            Kind::Int(IntTy::U32) => Some(CTy::Int(32)),
            Kind::Bool => Some(CTy::Bool),
            Kind::Tuple(l) if self.list_empty(l) => Some(CTy::Unit),
            Kind::Never => Some(CTy::Unit),
            Kind::Adt(id, l) if self.list_empty(l) => {
                self.names.items.get(&id).map(|n| CTy::Named(n.clone()))
            }
            _ => None,
        }
    }

    /// Whether a value of the type is used by value any number of times.
    fn copy(&self, t: Ty) -> bool {
        match self.kind(t) {
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Never => true,
            Kind::Tuple(l) => self.list_empty(l),
            Kind::Adt(id, _) => self.sigs.adts.get(&id).is_some_and(|a| a.copy),
            _ => false,
        }
    }

    /// Whether a value of the type needs nothing done at the end of its life.
    pub fn plain(&self, t: Ty) -> bool {
        match self.kind(t) {
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Never | Kind::Float(_) => true,
            Kind::Tuple(l) => self.list_empty(l),
            Kind::Adt(id, _) => self.sigs.adts.get(&id).is_some_and(|a| {
                !a.not_discard
                    && a.fields.iter().all(|f| f.logical || self.plain(f.ty))
                    && a.variants
                        .iter()
                        .all(|v| v.payload.iter().all(|p| self.plain(*p)))
            }),
            _ => false,
        }
    }
}

struct Lw<'a> {
    resolved: &'a Resolved,
    checked: &'a Checked,
    tys: Types<'a>,
    body: &'a Body,
    file: FileId,
    text: &'a str,
    /// the statements of each block being written, innermost last
    blocks: Vec<Vec<Stmt>>,
    /// the core names declared in each block, for `end`
    scopes: Vec<Vec<String>>,
    /// each loop being written: its label and how many scopes are outside it
    loops: Vec<(String, usize)>,
    /// the core name of each local, by its declaring token
    names: HashMap<u32, String>,
    taken: FastSet<String>,
    next: u32,
    /// each local declared with no value: whether it has one yet, on the
    /// path being written (`values.local`)
    deferred: HashMap<u32, Given>,
    /// how many loops are around each local declared with no value
    deferred_depth: HashMap<u32, usize>,
}

/// Whether a local declared with no value has been given one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    No,
    /// at this assignment
    Yes(Span),
    /// on some paths here and not on others
    Some(Span),
}

/// The states of the locals after branches that meet: a branch that does
/// not reach the meeting does not count.
fn meet(states: Vec<HashMap<u32, Given>>) -> Option<HashMap<u32, Given>> {
    let mut it = states.into_iter();
    let mut out = it.next()?;
    for other in it {
        for (k, v) in out.iter_mut() {
            let w = other.get(k).copied().unwrap_or(Given::No);
            *v = match (*v, w) {
                (Given::Yes(a), Given::Yes(_)) => Given::Yes(a),
                (Given::No, Given::No) => Given::No,
                (Given::Yes(s) | Given::Some(s), _) | (_, Given::Yes(s) | Given::Some(s)) => {
                    Given::Some(s)
                }
            };
        }
    }
    Some(out)
}

fn is_expr_kind(k: K) -> bool {
    !k.is_token()
        && !matches!(
            k,
            K::Error | K::Args | K::MatchArm | K::FieldInit | K::PathSeg | K::GenericArgs
        )
        && !matches!(
            k,
            K::WildPat
                | K::IdentPat
                | K::LitPat
                | K::RefPat
                | K::TuplePat
                | K::PathPat
                | K::TupleStructPat
                | K::StructPat
                | K::RestPat
                | K::WitnessPat
        )
        && !matches!(
            k,
            K::PathType
                | K::RefType
                | K::ProofType
                | K::ArrayType
                | K::SliceType
                | K::TupleType
                | K::FnType
                | K::ClosureType
                | K::ArrowType
                | K::QualifiedType
        )
}

fn exprs(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|c| is_expr_kind(c.kind())).collect()
}

fn first_expr(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| is_expr_kind(c.kind()))
}

/// The name tokens of a path's segments.
fn segments(path: Node<'_>) -> Vec<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .filter_map(|seg| {
            seg.children()
                .find(|c| matches!(c.kind(), K::Ident | K::SelfLower | K::SelfUpper))
        })
        .collect()
}

pub(crate) fn function(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    id: FnId,
    f: &FnSig,
    body: &Body,
) -> R<FnDecl> {
    let world = &resolved.world;
    let file = world.file(f.file);
    let tree = &file.parsed.tree;
    let decl = tree.node(f.node);
    let tys = Types {
        sigs: &checked.sigs,
        names,
        local: Some(&body.local),
    };
    if !f.generics.is_empty() {
        return Err(ny(f.name_span, "a generic function", "a generic function"));
    }
    let mut lw = Lw {
        resolved,
        checked,
        tys,
        body,
        file: f.file,
        text: &file.text,
        blocks: vec![Vec::new()],
        scopes: vec![Vec::new()],
        loops: Vec::new(),
        names: HashMap::default(),
        taken: FastSet::default(),
        next: 0,
        deferred: HashMap::default(),
        deferred_depth: HashMap::default(),
    };
    let mut params = Vec::new();
    let core_mode = |m: Mode| match m {
        Mode::Val => proverb_core::Mode::Val,
        Mode::Shr => proverb_core::Mode::Shr,
        Mode::Mut => proverb_core::Mode::Mut,
    };
    if let (Some((mode, tok)), Some(owner)) = (f.receiver, f.owner) {
        let ty = checked.sigs.impls[owner.0 as usize].self_ty;
        let span = tree.node(tok).span();
        let ty = lw.core_ty(ty, span)?;
        let name = lw.declare(tok, "self");
        params.push(Param {
            name,
            mode: core_mode(mode),
            ty,
        });
    }
    for p in &f.params {
        let ty = lw.core_ty(p.ty, p.span)?;
        let name = lw.declare(p.decl, &p.name);
        params.push(Param {
            name,
            mode: core_mode(p.mode),
            ty,
        });
    }
    let ret_span = f.ret_span.unwrap_or(f.name_span);
    let ret = lw.core_ty(f.ret, ret_span)?;
    if f.ret_mode != Mode::Val {
        return Err(ny(
            ret_span,
            "returned by a mode",
            "an accessor, a function that returns by `&` or `&mut`",
        ));
    }
    // what the function needs and gives, as propositions over its
    // parameters and its result
    let mut needs_p = Vec::new();
    let mut gives_p = Vec::new();
    if let Some(n) = decl.child(K::Needs) {
        lw.contract(n, &mut needs_p)?;
    }
    if let Some(g) = decl.child(K::Gives) {
        lw.contract(g, &mut gives_p)?;
    }
    let block = decl
        .child(K::Block)
        .ok_or_else(|| ny(f.name_span, "no body", "a function with no body"))?;
    let unit = matches!(ret, CTy::Unit);
    let value = lw.block_value(block)?;
    if let Some(v) = value {
        let v = if unit { Operand::Unit } else { v };
        lw.emit(Stmt::Ret(v, Vec::new()));
    }
    let stmts = lw.blocks.pop().unwrap_or_default();
    let _ = id;
    Ok(FnDecl {
        name: names.fns[&id].clone(),
        params,
        lparams: Vec::new(),
        needs: Vec::new(),
        needs_p,
        ret,
        gives: Vec::new(),
        gives_p,
        body: Some(Stmt::Block(stmts)),
    })
}

impl<'a> Lw<'a> {
    // ---- bookkeeping ------------------------------------------------------

    fn emit(&mut self, s: Stmt) {
        self.blocks.last_mut().expect("a block is open").push(s);
    }

    fn core_ty(&self, t: Ty, at: Span) -> R<CTy> {
        self.tys
            .core_ty(t)
            .ok_or_else(|| ny(at, "of this type", "a value of a type other than `u32`, `bool`, `()` and the program's structs and enums"))
    }

    /// A fresh core name for a local of the source.
    fn declare(&mut self, decl: u32, name: &str) -> String {
        let mut n = name.to_string();
        let mut i = 0;
        while self.taken.contains(&n) {
            i += 1;
            n = format!("{name}_{i}");
        }
        self.taken.insert(n.clone());
        self.names.insert(decl, n.clone());
        n
    }

    /// A temporary of a type, declared in the current block.
    fn temp(&mut self, ty: CTy) -> String {
        let name = loop {
            let n = format!("_t{}", self.next);
            self.next += 1;
            if !self.taken.contains(&n) {
                break n;
            }
        };
        self.taken.insert(name.clone());
        self.emit(Stmt::Var(name.clone(), ty));
        self.scopes
            .last_mut()
            .expect("a scope is open")
            .push(name.clone());
        name
    }

    fn open(&mut self) {
        self.blocks.push(Vec::new());
        self.scopes.push(Vec::new());
    }

    /// Close a block: its locals leave scope, newest first.
    fn close(&mut self, ended: bool) -> Stmt {
        let scope = self.scopes.pop().unwrap_or_default();
        let mut stmts = self.blocks.pop().unwrap_or_default();
        if !ended {
            for name in scope.into_iter().rev() {
                stmts.push(Stmt::End(name));
            }
        }
        Stmt::Block(stmts)
    }

    /// `end` for the locals of every scope from `depth` in, before a jump
    /// out of them.
    fn end_from(&mut self, depth: usize) {
        let names: Vec<String> = self.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev().cloned())
            .collect();
        for n in names {
            self.emit(Stmt::End(n));
        }
    }

    fn ty_of(&self, n: Node<'_>) -> R<Ty> {
        self.body
            .exprs
            .get(&n.index())
            .copied()
            .ok_or_else(|| ny(n.span(), "here", "an expression whose type was not found"))
    }

    fn def(&self, tok: Node<'_>) -> Option<Def> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        uses.binary_search_by_key(&tok.index(), |u| u.at)
            .ok()
            .map(|i| uses[i].def)
    }

    fn local_of(&self, path: Node<'_>) -> Option<u32> {
        let names = segments(path);
        if names.len() != 1 {
            return None;
        }
        match self.def(names[0]) {
            Some(Def::Local(l)) if l.kind != LocalKind::Generic => Some(l.decl),
            _ => None,
        }
    }

    fn name_of(&self, decl: u32, at: Span) -> R<String> {
        self.names
            .get(&decl)
            .cloned()
            .ok_or_else(|| ny(at, "here", "a name bound where the core cannot bind it yet"))
    }

    // ---- places and operands -----------------------------------------------

    /// A place: a local, or a field of a local.
    fn place(&mut self, e: Node<'a>) -> R<Place> {
        match e.kind() {
            K::ParenExpr => match first_expr(e) {
                Some(i) => self.place(i),
                None => Err(ny(e.span(), "here", "this place")),
            },
            K::PathExpr => match self.local_of(e) {
                Some(decl) => {
                    let x = self.name_of(decl, e.span())?;
                    match self.deferred.get(&decl) {
                        Some(Given::No) => {
                            return Err(Box::new(crate::codes::not_assigned(&x, e.span(), None)));
                        }
                        Some(Given::Some(s)) => {
                            return Err(Box::new(crate::codes::not_assigned(
                                &x,
                                e.span(),
                                Some(*s),
                            )));
                        }
                        _ => {}
                    }
                    Ok(Place::Loc(x))
                }
                None => Err(ny(
                    e.span(),
                    "not a local",
                    "a place that is not a local or a field of one",
                )),
            },
            K::FieldExpr => {
                let base = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this field"))?;
                let field = e
                    .children()
                    .skip_while(|c| c.kind() != K::Dot)
                    .find(|c| c.kind() == K::Ident)
                    .ok_or_else(|| ny(e.span(), "here", "a field of a tuple"))?;
                match self.place(base)? {
                    Place::Loc(x) => Ok(Place::Field(x, field.text(self.text).to_string())),
                    Place::Field(..) => {
                        Err(ny(e.span(), "a field of a field", "a field of a field"))
                    }
                }
            }
            _ => Err(ny(
                e.span(),
                "not a place",
                "a borrow of a value that is not a place",
            )),
        }
    }

    /// Whether an expression names a place, without writing anything.
    fn is_place(&self, e: Node<'_>) -> bool {
        match e.kind() {
            K::ParenExpr => first_expr(e).is_some_and(|i| self.is_place(i)),
            K::PathExpr => self.local_of(e).is_some(),
            K::FieldExpr => first_expr(e).is_some_and(|b| self.is_place(b)),
            _ => false,
        }
    }

    /// The value of an expression, as an operand.
    fn operand(&mut self, e: Node<'a>) -> R<Operand> {
        if e.kind() == K::Lit {
            return self.literal(e);
        }
        if e.kind() == K::TupleExpr && first_expr(e).is_none() {
            return Ok(Operand::Unit);
        }
        if self.is_place(e) {
            let ty = self.ty_of(e)?;
            let p = self.place(e)?;
            return Ok(if self.tys.copy(ty) {
                Operand::Copy(p)
            } else {
                Operand::Move(p)
            });
        }
        let ty = self.ty_of(e)?;
        if matches!(self.tys.kind(ty), Kind::Never) {
            self.effect(e)?;
            return Ok(Operand::Unit);
        }
        let core = self.core_ty(ty, e.span())?;
        if matches!(core, CTy::Unit) {
            self.effect(e)?;
            return Ok(Operand::Unit);
        }
        let t = self.temp(core);
        self.compute_into(e, Place::Loc(t.clone()))?;
        Ok(Operand::Move(Place::Loc(t)))
    }

    fn literal(&mut self, e: Node<'_>) -> R<Operand> {
        let Some(tok) = e.children().next() else {
            return Err(ny(e.span(), "here", "this literal"));
        };
        match tok.kind() {
            K::True => Ok(Operand::Bool(true)),
            K::False => Ok(Operand::Bool(false)),
            K::Int => {
                let text: String = tok.text(self.text).chars().filter(|c| *c != '_').collect();
                let digits = text.trim_end_matches("u32");
                digits.parse::<u64>().map(Operand::Nat).map_err(|_| {
                    ny(
                        e.span(),
                        "here",
                        "an integer literal of a type other than `u32`",
                    )
                })
            }
            _ => Err(ny(
                e.span(),
                "here",
                "a literal other than an integer or a `bool`",
            )),
        }
    }

    /// Compute an expression into a moved-out place.
    fn compute_into(&mut self, e: Node<'a>, dst: Place) -> R<()> {
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.compute_into(exprs(e)[0], dst),
            K::IfExpr => self.if_expr(e, Some(dst)),
            K::MatchExpr => self.match_expr(e, Some(dst)),
            K::Block => {
                self.open();
                let v = self.block_value(e)?;
                let ended = v.is_none();
                if let Some(v) = v {
                    self.emit(Stmt::Assign(dst, RVal::Use(v)));
                }
                let b = self.close(ended);
                self.emit(b);
                Ok(())
            }
            _ => {
                let r = self.rval(e)?;
                self.emit(Stmt::Assign(dst, r));
                Ok(())
            }
        }
    }

    /// A right-hand side: what can be assigned to a place in one statement.
    fn rval(&mut self, e: Node<'a>) -> R<RVal> {
        match e.kind() {
            K::BinExpr => self.binary(e),
            K::PrefixExpr if e.child(K::Bang).is_some() => {
                let inner = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this negation"))?;
                let c = self.operand(inner)?;
                Ok(RVal::Use(self.not(c)))
            }
            K::CallExpr => self.call(e),
            K::MethodCall => self.method_call(e),
            K::StructExpr => self.struct_expr(e),
            K::PathExpr if !self.is_place(e) => self.unit_variant(e),
            _ => Ok(RVal::Use(self.operand(e)?)),
        }
    }

    /// `!c`, as a `case` on `c`.
    fn not(&mut self, c: Operand) -> Operand {
        let t = self.temp(CTy::Bool);
        self.emit(Stmt::Ite(
            c,
            Box::new(Stmt::Assign(
                Place::Loc(t.clone()),
                RVal::Use(Operand::Bool(false)),
            )),
            Box::new(Stmt::Assign(
                Place::Loc(t.clone()),
                RVal::Use(Operand::Bool(true)),
            )),
        ));
        Operand::Move(Place::Loc(t))
    }

    fn operator(&self, n: Node<'_>) -> String {
        let toks: Vec<Node<'_>> = n.children().filter(|c| c.is_token()).collect();
        match (toks.first(), toks.last()) {
            (Some(a), Some(b)) => {
                self.text[a.span().start as usize..b.span().end as usize].to_string()
            }
            _ => String::new(),
        }
    }

    fn binary(&mut self, e: Node<'a>) -> R<RVal> {
        let parts = exprs(e);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return Err(ny(e.span(), "here", "this operation"));
        };
        let op = self.operator(e);
        // the operands of `&&` and `||` are evaluated only as far as needed
        if op == "&&" || op == "||" {
            let a = self.operand(l)?;
            let t = self.temp(CTy::Bool);
            let dst = Place::Loc(t.clone());
            self.open();
            let b = self.operand(r)?;
            self.emit(Stmt::Assign(dst.clone(), RVal::Use(b)));
            let rest = self.close(false);
            let short = Stmt::Assign(dst, RVal::Use(Operand::Bool(op == "||")));
            let (then, els) = if op == "&&" {
                (rest, short)
            } else {
                (short, rest)
            };
            self.emit(Stmt::Ite(a, Box::new(then), Box::new(els)));
            return Ok(RVal::Use(Operand::Move(Place::Loc(t))));
        }
        let ty = self.ty_of(l)?;
        if !matches!(self.tys.kind(ty), Kind::Int(IntTy::U32) | Kind::Bool) {
            return Err(ny(
                e.span(),
                "here",
                "an operator on a type other than `u32` and `bool`",
            ));
        }
        let a = self.operand(l)?;
        let b = self.operand(r)?;
        let prim = |name: &str, x: Operand, y: Operand| RVal::Prim(name.to_string(), x, y);
        Ok(match op.as_str() {
            "+" => prim("add", a, b),
            "-" => prim("sub", a, b),
            "*" => prim("mul", a, b),
            "/" => prim("div", a, b),
            "==" => prim("eq", a, b),
            // `a != b` is `!(a == b)`: the core's `ne` gives no `bool`
            "!=" => {
                let t = self.temp(CTy::Bool);
                self.emit(Stmt::Assign(Place::Loc(t.clone()), prim("eq", a, b)));
                RVal::Use(self.not(Operand::Move(Place::Loc(t))))
            }
            "<" => prim("lt", a, b),
            ">" => prim("lt", b, a),
            "<=" | ">=" => {
                // `a <= b` is `!(b < a)`, and `a >= b` is `!(a < b)`
                let (x, y) = if op == "<=" { (b, a) } else { (a, b) };
                let t = self.temp(CTy::Bool);
                self.emit(Stmt::Assign(Place::Loc(t.clone()), prim("lt", x, y)));
                RVal::Use(self.not(Operand::Move(Place::Loc(t))))
            }
            _ => return Err(ny(e.span(), "here", &format!("the operator `{op}`"))),
        })
    }

    fn args(&mut self, call: Node<'a>, modes: &[Mode]) -> R<Vec<Arg>> {
        let args: Vec<Node<'a>> = call.child(K::Args).map(exprs).unwrap_or_default();
        let mut out = Vec::new();
        for (i, a) in args.into_iter().enumerate() {
            let mode = modes.get(i).copied().unwrap_or(Mode::Val);
            out.push(self.arg(a, mode)?);
        }
        Ok(out)
    }

    fn arg(&mut self, a: Node<'a>, mode: Mode) -> R<Arg> {
        let inner = if a.kind() == K::RefExpr {
            first_expr(a)
        } else {
            Some(a)
        };
        let inner = inner.ok_or_else(|| ny(a.span(), "here", "this argument"))?;
        Ok(match mode {
            Mode::Val => Arg::Val(self.operand(inner)?),
            Mode::Shr => Arg::Shr(self.place(inner)?),
            Mode::Mut => Arg::Mut(self.place(inner)?),
        })
    }

    fn fn_called(&self, call: Node<'_>) -> Option<(FnId, &'a FnSig)> {
        let callee = first_expr(call)?;
        if callee.kind() != K::PathExpr {
            return None;
        }
        let names = segments(callee);
        let last = *names.last()?;
        let sigs = &self.checked.sigs;
        match self.def(last)? {
            Def::Item(id) => sigs
                .fn_of_item
                .get(&id)
                .map(|f| (*f, &sigs.fns[f.0 as usize])),
            Def::Member if names.len() >= 2 => {
                let base = self.def(names[names.len() - 2])?;
                let Def::Item(adt) = base else { return None };
                let name = last.text(self.text);
                sigs.impls_of
                    .get(&adt)?
                    .iter()
                    .flat_map(|i| sigs.impls[i.0 as usize].methods.iter())
                    .find(|f| sigs.fns[f.0 as usize].name == name)
                    .map(|f| (*f, &sigs.fns[f.0 as usize]))
            }
            _ => None,
        }
    }

    /// A function of the standard library is declared and not yet
    /// written (`mod.std.pending`), so it has no core form to call.
    fn not_std(&self, f: FnId, at: Span) -> R<()> {
        let file = self.checked.sigs.fns[f.0 as usize].file;
        if self
            .resolved
            .world
            .in_std(self.resolved.world.file(file).module)
        {
            return Err(ny(
                at,
                "called here",
                "a call of a function of the standard library",
            ));
        }
        Ok(())
    }

    fn modes_of(f: &FnSig) -> Vec<Mode> {
        f.receiver
            .map(|(m, _)| m)
            .into_iter()
            .chain(f.params.iter().map(|p| p.mode))
            .collect()
    }

    fn call(&mut self, e: Node<'a>) -> R<RVal> {
        let callee = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this call"))?;
        // `assert(c)`, of `std::ops`
        if callee.kind() == K::PathExpr
            && let Some(last) = segments(callee).last().copied()
            && let Some(Def::Item(id)) = self.def(last)
            && self.resolved.world.is_std_item(id, "ops", "assert")
        {
            let args: Vec<Node<'a>> = e.child(K::Args).map(exprs).unwrap_or_default();
            let [c] = args.as_slice() else {
                return Err(ny(e.span(), "here", "this call of `assert`"));
            };
            let c = self.operand(*c)?;
            self.emit(Stmt::Assert(c));
            return Ok(RVal::Use(Operand::Unit));
        }
        // a variant with a payload
        if callee.kind() == K::PathExpr
            && let Some(last) = segments(callee).last().copied()
            && let Some(Def::Variant(id, v)) = self.def(last)
        {
            let enum_name = self
                .tys
                .names
                .items
                .get(&id)
                .cloned()
                .ok_or_else(|| ny(e.span(), "here", "a value of this enum"))?;
            let variant = self.checked.sigs.adts[&id].variants[v as usize]
                .name
                .clone();
            let args: Vec<Node<'a>> = e.child(K::Args).map(exprs).unwrap_or_default();
            let mut ops = Vec::new();
            for a in args {
                ops.push(self.operand(a)?);
            }
            return Ok(RVal::Enum(enum_name, variant, ops));
        }
        let (fid, f) = self.fn_called(e).ok_or_else(|| {
            ny(
                callee.span(),
                "called here",
                "a call of something other than a function of the program",
            )
        })?;
        self.not_std(fid, callee.span())?;
        let modes = Self::modes_of(f);
        let args = self.args(e, &modes)?;
        Ok(RVal::Call(
            self.tys.names.fns[&fid].clone(),
            args,
            Vec::new(),
            Vec::new(),
        ))
    }

    fn method_call(&mut self, e: Node<'a>) -> R<RVal> {
        let recv = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this call"))?;
        let name_tok = e
            .children()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| c.kind() == K::Ident)
            .ok_or_else(|| ny(e.span(), "here", "this call"))?;
        let rty = self.ty_of(recv)?;
        let Kind::Adt(adt, _) = self.tys.kind(rty) else {
            return Err(ny(
                name_tok.span(),
                "here",
                "a method of a type other than the program's structs and enums",
            ));
        };
        let sigs = &self.checked.sigs;
        let name = name_tok.text(self.text);
        let found = sigs
            .impls_of
            .get(&adt)
            .into_iter()
            .flatten()
            .flat_map(|i| sigs.impls[i.0 as usize].methods.iter())
            .find(|f| sigs.fns[f.0 as usize].name == name)
            .copied()
            .ok_or_else(|| {
                ny(
                    name_tok.span(),
                    "here",
                    "a method the program does not declare",
                )
            })?;
        self.not_std(found, name_tok.span())?;
        let f = &sigs.fns[found.0 as usize];
        let Some((mode, _)) = f.receiver else {
            return Err(ny(name_tok.span(), "here", "this call"));
        };
        let mut args = vec![self.arg(recv, mode)?];
        let rest: Vec<Node<'a>> = e.child(K::Args).map(exprs).unwrap_or_default();
        for (a, p) in rest.into_iter().zip(&f.params) {
            args.push(self.arg(a, p.mode)?);
        }
        Ok(RVal::Call(
            self.tys.names.fns[&found].clone(),
            args,
            Vec::new(),
            Vec::new(),
        ))
    }

    fn struct_expr(&mut self, e: Node<'a>) -> R<RVal> {
        let ty = self.ty_of(e)?;
        let Kind::Adt(id, _) = self.tys.kind(ty) else {
            return Err(ny(e.span(), "here", "this struct"));
        };
        let name = self
            .tys
            .names
            .items
            .get(&id)
            .cloned()
            .ok_or_else(|| ny(e.span(), "here", "a value of this struct"))?;
        let adt = &self.checked.sigs.adts[&id];
        let mut given: HashMap<String, Operand> = HashMap::default();
        for init in e.children().filter(|c| c.kind() == K::FieldInit) {
            let Some(fname) = init.child(K::Ident) else {
                continue;
            };
            let fname = fname.text(self.text).to_string();
            let value = match first_expr(init) {
                Some(v) => self.operand(v)?,
                None => {
                    // `name` alone is the local of that name
                    let tok = init.child(K::Ident).expect("checked above");
                    let decl = match self.def(tok) {
                        Some(Def::Local(l)) => l.decl,
                        _ => return Err(ny(init.span(), "here", "this field")),
                    };
                    let x = self.name_of(decl, init.span())?;
                    let fty = self.body.locals.get(&decl).map(|l| l.ty);
                    match fty {
                        Some(t) if self.tys.copy(t) => Operand::Copy(Place::Loc(x)),
                        _ => Operand::Move(Place::Loc(x)),
                    }
                }
            };
            given.insert(fname, value);
        }
        // in the order the struct declares its fields
        let fields = adt
            .fields
            .iter()
            .filter(|f| !f.logical)
            .filter_map(|f| given.remove(&f.name).map(|v| (f.name.clone(), v)))
            .collect();
        Ok(RVal::Struct(name, fields))
    }

    fn unit_variant(&mut self, e: Node<'a>) -> R<RVal> {
        let last = segments(e)
            .last()
            .copied()
            .ok_or_else(|| ny(e.span(), "here", "this name"))?;
        match self.def(last) {
            Some(Def::Variant(id, v)) => {
                let enum_name = self
                    .tys
                    .names
                    .items
                    .get(&id)
                    .cloned()
                    .ok_or_else(|| ny(e.span(), "here", "a value of this enum"))?;
                let variant = self.checked.sigs.adts[&id].variants[v as usize]
                    .name
                    .clone();
                Ok(RVal::Enum(enum_name, variant, Vec::new()))
            }
            _ => Err(ny(
                e.span(),
                "here",
                "a use of a name that is not a local or a variant",
            )),
        }
    }

    // ---- statements --------------------------------------------------------

    /// The statements of a block, and its value: `None` when every path
    /// leaves it by `return`, `break` or `continue`.
    fn block_value(&mut self, block: Node<'a>) -> R<Option<Operand>> {
        let stmts: Vec<Node<'a>> = block.children().filter(|c| !c.is_token()).collect();
        let tail = stmts
            .last()
            .copied()
            .filter(|s| s.kind() == K::ExprStmt && s.child(K::Semi).is_none());
        for s in &stmts {
            if tail.is_some_and(|t| t.index() == s.index()) {
                break;
            }
            if !self.statement(*s)? {
                return Ok(None);
            }
        }
        match tail.and_then(first_expr) {
            Some(e) => {
                let ty = self.ty_of(e)?;
                if matches!(self.tys.kind(ty), Kind::Never) {
                    self.effect(e)?;
                    return Ok(None);
                }
                Ok(Some(self.operand(e)?))
            }
            None => Ok(Some(Operand::Unit)),
        }
    }

    /// A statement; whether control can reach the end of it.
    fn statement(&mut self, s: Node<'a>) -> R<bool> {
        match s.kind() {
            K::LetStmt => {
                self.let_stmt(s)?;
                Ok(true)
            }
            K::ExprStmt => match first_expr(s) {
                Some(e) => {
                    self.effect(e)?;
                    let ty = self.ty_of(e)?;
                    Ok(!matches!(self.tys.kind(ty), Kind::Never))
                }
                None => Ok(true),
            },
            _ => Err(ny(s.span(), "here", "this statement")),
        }
    }

    fn let_stmt(&mut self, s: Node<'a>) -> R<()> {
        let pat = s.children().find(|c| {
            matches!(
                c.kind(),
                K::IdentPat | K::WildPat | K::TuplePat | K::StructPat | K::TupleStructPat
            )
        });
        let init = s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| is_expr_kind(c.kind()));
        let Some(pat) = pat.filter(|p| p.kind() == K::IdentPat) else {
            return Err(ny(
                s.span(),
                "here",
                "a `let` with a pattern other than a name",
            ));
        };
        if init.is_some_and(|i| i.kind() == K::RefExpr) {
            return Err(ny(s.span(), "here", "an alias, `let x = &p;`"));
        }
        let name_tok = pat
            .child(K::Ident)
            .ok_or_else(|| ny(s.span(), "here", "this `let`"))?;
        let local = self
            .body
            .locals
            .get(&name_tok.index())
            .copied()
            .ok_or_else(|| ny(s.span(), "here", "this `let`"))?;
        let ty = self.core_ty(local.ty, name_tok.span())?;
        let x = self.declare(name_tok.index(), name_tok.text(self.text));
        self.emit(Stmt::Var(x.clone(), ty));
        self.scopes
            .last_mut()
            .expect("a scope is open")
            .push(x.clone());
        match init {
            Some(e) => self.compute_into(e, Place::Loc(x)),
            None => {
                if local.mutable {
                    return Err(ny(s.span(), "here", "a `let mut` with no value"));
                }
                self.deferred.insert(name_tok.index(), Given::No);
                self.deferred_depth
                    .insert(name_tok.index(), self.loops.len());
                Ok(())
            }
        }
    }

    /// An expression for what it does, its value dropped.
    fn effect(&mut self, e: Node<'a>) -> R<()> {
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.effect(exprs(e)[0]),
            K::AssignExpr => self.assign(e),
            K::IfExpr => self.if_expr(e, None),
            K::MatchExpr => self.match_expr(e, None),
            K::WhileExpr => self.while_expr(e),
            K::LoopExpr => self.loop_expr(e),
            K::Block => {
                self.open();
                let v = self.block_value(e)?;
                let b = self.close(v.is_none());
                self.emit(b);
                Ok(())
            }
            K::BreakExpr | K::ContinueExpr => {
                if first_expr(e).is_some() {
                    return Err(ny(e.span(), "here", "a `break` with a value"));
                }
                let Some((label, depth)) = self.loops.last().cloned() else {
                    return Err(ny(e.span(), "here", "this `break`"));
                };
                self.end_from(depth);
                self.emit(if e.kind() == K::BreakExpr {
                    Stmt::Brk(label)
                } else {
                    Stmt::Cont(label)
                });
                Ok(())
            }
            K::ReturnExpr => {
                let v = match first_expr(e) {
                    Some(v) => self.operand(v)?,
                    None => Operand::Unit,
                };
                self.emit(Stmt::Ret(v, Vec::new()));
                Ok(())
            }
            K::CallExpr | K::MethodCall => {
                // `assert` is a statement of its own, with no value
                let r = self.rval(e)?;
                if let RVal::Use(_) = r {
                    return Ok(());
                }
                let ty = self.ty_of(e)?;
                let core = self.core_ty(ty, e.span())?;
                let t = self.temp(core);
                self.emit(Stmt::Assign(Place::Loc(t), r));
                Ok(())
            }
            K::ProveExpr => self.prove(e),
            K::QuantExpr | K::TakeExpr | K::UsingExpr | K::WithPerms | K::WitnessExpr | K::Hole => {
                Err(ny(e.span(), "here", "logical code and permissions"))
            }
            _ => {
                let o = self.operand(e)?;
                let _ = o;
                Ok(())
            }
        }
    }

    // ---- propositions ------------------------------------------------------

    /// The propositions of a `needs` or `gives` clause. A permission is not
    /// covered yet.
    fn contract(&mut self, clause: Node<'a>, out: &mut Vec<Term>) -> R<()> {
        for item in clause.children().filter(|c| c.kind() == K::ContractItem) {
            let prop = item
                .child(K::ProofType)
                .and_then(first_expr)
                .ok_or_else(|| ny(item.span(), "here", "a permission in a contract"))?;
            self.conjuncts(prop, out)?;
        }
        Ok(())
    }

    /// `prove(p)`, or `prove(p) by _`: the core's search stands in for the
    /// hole. A proof written out is not covered yet.
    fn prove(&mut self, e: Node<'a>) -> R<()> {
        if let Some(by) = e
            .children()
            .find(|c| !c.is_token() && c.kind() != K::ParenExpr)
            && by.kind() != K::Hole
        {
            return Err(ny(by.span(), "here", "a proof written out"));
        }
        let prop = e
            .child(K::ParenExpr)
            .ok_or_else(|| ny(e.span(), "here", "this `prove`"))?;
        let mut terms = Vec::new();
        self.conjuncts(prop, &mut terms)?;
        for t in terms {
            self.emit(Stmt::Prove(t));
        }
        Ok(())
    }

    /// A proposition, split at `&&`: the core states facts one at a time.
    fn conjuncts(&mut self, e: Node<'a>, out: &mut Vec<Term>) -> R<()> {
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.conjuncts(exprs(e)[0], out),
            K::BinExpr if self.operator(e) == "&&" => {
                for part in exprs(e) {
                    self.conjuncts(part, out)?;
                }
                Ok(())
            }
            _ => {
                out.push(self.term(e)?);
                Ok(())
            }
        }
    }

    /// A logical term: literals, names of parameters, locals and the
    /// result, arithmetic, comparisons and `!`.
    fn term(&mut self, e: Node<'a>) -> R<Term> {
        let app = |f: &str, args: Vec<Term>| {
            args.into_iter().fold(Term::Const(f.to_string()), |f, a| {
                Term::App(Box::new(f), Box::new(a))
            })
        };
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.term(exprs(e)[0]),
            K::Lit => match self.literal(e)? {
                Operand::Nat(n) => Ok(Term::Nat(n)),
                Operand::Bool(b) => Ok(Term::Bool(b)),
                _ => Err(ny(e.span(), "here", "this literal in a proposition")),
            },
            K::PathExpr => {
                let names = segments(e);
                match names.as_slice() {
                    [one] => match self.def(*one) {
                        Some(Def::Local(l)) if l.kind == LocalKind::Result => {
                            Ok(Term::Var("result".to_string()))
                        }
                        Some(Def::Local(l)) if l.kind != LocalKind::Generic => {
                            Ok(Term::Var(self.name_of(l.decl, e.span())?))
                        }
                        _ => Err(ny(e.span(), "here", "this name in a proposition")),
                    },
                    _ => Err(ny(e.span(), "here", "this path in a proposition")),
                }
            }
            K::PrefixExpr if self.operator(e) == "!" => {
                let inner = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this `!`"))?;
                Ok(app("not", vec![self.term(inner)?]))
            }
            K::BinExpr => {
                let parts = exprs(e);
                let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
                    return Err(ny(e.span(), "here", "this operation"));
                };
                let op = self.operator(e);
                let (a, b) = (self.term(l)?, self.term(r)?);
                Ok(match op.as_str() {
                    "+" => app("add", vec![a, b]),
                    "-" => app("sub", vec![a, b]),
                    "*" => app("mul", vec![a, b]),
                    "/" => app("div", vec![a, b]),
                    "==" | "===" => app("eq", vec![a, b]),
                    "!=" => app("ne", vec![a, b]),
                    "<" => app("lt", vec![a, b]),
                    ">" => app("lt", vec![b, a]),
                    "<=" => app("not", vec![app("lt", vec![b, a])]),
                    ">=" => app("not", vec![app("lt", vec![a, b])]),
                    _ => {
                        return Err(ny(e.span(), "here", "this operation in a proposition"));
                    }
                })
            }
            _ => Err(ny(e.span(), "here", "this part of a proposition")),
        }
    }

    fn assign(&mut self, e: Node<'a>) -> R<()> {
        let parts = exprs(e);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return Err(ny(e.span(), "here", "this assignment"));
        };
        if l.kind() != K::PathExpr {
            return Err(ny(
                l.span(),
                "here",
                "an assignment to anything but a local",
            ));
        }
        let decl = self
            .local_of(l)
            .ok_or_else(|| ny(l.span(), "here", "an assignment to anything but a local"))?;
        let x = self.name_of(decl, l.span())?;
        let op = self.operator(e);
        let lty = self.ty_of(l)?;
        let core = self.core_ty(lty, l.span())?;
        // the new value, computed before the old one is let go
        let value = if op == "=" {
            self.operand(r)?
        } else {
            let base = op.trim_end_matches('=');
            let name = match base {
                "+" => "add",
                "-" => "sub",
                "*" => "mul",
                "/" => "div",
                _ => return Err(ny(e.span(), "here", &format!("the operator `{op}`"))),
            };
            let a = Operand::Copy(Place::Loc(x.clone()));
            let b = self.operand(r)?;
            let t = self.temp(core.clone());
            self.emit(Stmt::Assign(
                Place::Loc(t.clone()),
                RVal::Prim(name.to_string(), a, b),
            ));
            Operand::Move(Place::Loc(t))
        };
        // a local declared with no value is given one once (`values.local`)
        if let Some(state) = self.deferred.get(&decl).copied() {
            let in_loop = self
                .deferred_depth
                .get(&decl)
                .is_some_and(|d| *d < self.loops.len());
            let first = match state {
                Given::Yes(s) | Given::Some(s) => Some(s),
                Given::No => None,
            };
            if first.is_some() || in_loop {
                return Err(Box::new(crate::codes::assigned_twice(
                    &x,
                    e.span(),
                    first,
                    in_loop,
                )));
            }
            self.deferred.insert(decl, Given::Yes(e.span()));
        } else {
            // the core assigns only to a moved-out place: the old value goes
            // first
            if !self.tys.plain(lty) {
                return Err(ny(
                    e.span(),
                    "here",
                    "an assignment that drops a value that is not plain",
                ));
            }
            let d = self.temp(core);
            self.emit(Stmt::Assign(
                Place::Loc(d),
                RVal::Use(Operand::Move(Place::Loc(x.clone()))),
            ));
        }
        self.emit(Stmt::Assign(Place::Loc(x), RVal::Use(value)));
        Ok(())
    }

    /// `if`, its value put in `dst` if it has one.
    fn if_expr(&mut self, e: Node<'a>, dst: Option<Place>) -> R<()> {
        let cond = exprs(e)
            .into_iter()
            .find(|c| c.kind() != K::Block)
            .ok_or_else(|| ny(e.span(), "here", "this `if`"))?;
        let c = self.operand(cond)?;
        let then = e
            .child(K::Block)
            .ok_or_else(|| ny(e.span(), "here", "this `if`"))?;
        let els = e
            .children()
            .skip_while(|c| c.kind() != K::Else)
            .find(|c| matches!(c.kind(), K::Block | K::IfExpr));
        // a local given its first value in a branch has one after the `if`
        // only if every branch gives it one
        let before = self.deferred.clone();
        let (a, a_ended) = self.branch(then, dst.clone())?;
        let after_a = std::mem::replace(&mut self.deferred, before.clone());
        let (b, b_ended) = match els {
            Some(b) => self.branch(b, dst)?,
            None => (Stmt::Block(Vec::new()), false),
        };
        let after_b = std::mem::replace(&mut self.deferred, before.clone());
        let reaching: Vec<HashMap<u32, Given>> = [(after_a, a_ended), (after_b, b_ended)]
            .into_iter()
            .filter(|(_, ended)| !ended)
            .map(|(s, _)| s)
            .collect();
        self.deferred = meet(reaching).unwrap_or(before);
        self.emit(Stmt::Ite(c, Box::new(a), Box::new(b)));
        Ok(())
    }

    /// A branch of an `if` or an arm of a `match`, as a block of its own.
    /// The block, and whether control leaves it some other way than its end.
    fn branch(&mut self, e: Node<'a>, dst: Option<Place>) -> R<(Stmt, bool)> {
        self.open();
        let ended = match dst {
            Some(dst) => {
                let ty = self.ty_of(e)?;
                if matches!(self.tys.kind(ty), Kind::Never) {
                    self.effect(e)?;
                    true
                } else {
                    self.compute_into(e, dst)?;
                    false
                }
            }
            None => {
                if e.kind() == K::Block {
                    self.block_value(e)?.is_none()
                } else {
                    self.effect(e)?;
                    let ty = self.ty_of(e)?;
                    matches!(self.tys.kind(ty), Kind::Never)
                }
            }
        };
        Ok((self.close(ended), ended))
    }

    /// `match` on an enum, by value.
    fn match_expr(&mut self, e: Node<'a>, dst: Option<Place>) -> R<()> {
        let scrut = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this `match`"))?;
        if scrut.kind() == K::RefExpr {
            return Err(ny(scrut.span(), "here", "a `match` on a borrow"));
        }
        let sty = self.ty_of(scrut)?;
        let Kind::Adt(id, _) = self.tys.kind(sty) else {
            return Err(ny(
                scrut.span(),
                "here",
                "a `match` on a value other than an enum",
            ));
        };
        let adt = &self.checked.sigs.adts[&id];
        let o = self.operand(scrut)?;
        let mut arms: Vec<Arm> = Vec::new();
        let mut rest: Option<Node<'a>> = None;
        let before = self.deferred.clone();
        let mut after: Vec<HashMap<u32, Given>> = Vec::new();
        for arm in e.children().filter(|c| c.kind() == K::MatchArm) {
            if arm.child(K::If).is_some() {
                return Err(ny(arm.span(), "here", "an arm with a guard"));
            }
            let pat = arm
                .children()
                .find(|c| !c.is_token() && !is_expr_kind(c.kind()))
                .ok_or_else(|| ny(arm.span(), "here", "this arm"))?;
            let body = arm
                .children()
                .filter(|c| is_expr_kind(c.kind()))
                .last()
                .ok_or_else(|| ny(arm.span(), "here", "this arm"))?;
            if pat.kind() == K::WildPat {
                rest = Some(body);
                continue;
            }
            let names: Vec<Node<'a>> = pat
                .children()
                .take_while(|c| c.kind() != K::LParen)
                .filter(|c| c.kind() == K::Ident)
                .collect();
            let Some(Def::Variant(_, v)) = names.last().and_then(|n| self.def(*n)) else {
                return Err(ny(
                    pat.span(),
                    "here",
                    "an arm with a pattern other than a variant",
                ));
            };
            let variant = adt.variants[v as usize].name.clone();
            self.open();
            let mut binds = Vec::new();
            for sub in pat.children().filter(|c| {
                matches!(
                    c.kind(),
                    K::IdentPat
                        | K::WildPat
                        | K::TuplePat
                        | K::TupleStructPat
                        | K::LitPat
                        | K::StructPat
                )
            }) {
                match sub.kind() {
                    K::IdentPat => {
                        let tok = sub
                            .child(K::Ident)
                            .ok_or_else(|| ny(sub.span(), "here", "this pattern"))?;
                        let x = self.declare(tok.index(), tok.text(self.text));
                        self.scopes.last_mut().expect("open").push(x.clone());
                        binds.push(x);
                    }
                    K::WildPat => {
                        let x = format!("_w{}", self.next);
                        self.next += 1;
                        self.taken.insert(x.clone());
                        self.scopes.last_mut().expect("open").push(x.clone());
                        binds.push(x);
                    }
                    _ => return Err(ny(sub.span(), "here", "a nested pattern")),
                }
            }
            let ended = self.arm_body(body, dst.clone())?;
            let stmt = self.close(ended);
            let state = std::mem::replace(&mut self.deferred, before.clone());
            if !ended {
                after.push(state);
            }
            arms.push(Arm {
                variant,
                binds,
                body: stmt,
            });
        }
        // `_` stands for every variant no arm names
        if let Some(body) = rest {
            let named: Vec<String> = arms.iter().map(|a| a.variant.clone()).collect();
            for v in adt.variants.iter().filter(|v| !named.contains(&v.name)) {
                self.open();
                let mut binds = Vec::new();
                for _ in &v.payload {
                    let x = format!("_w{}", self.next);
                    self.next += 1;
                    self.taken.insert(x.clone());
                    self.scopes.last_mut().expect("open").push(x.clone());
                    binds.push(x);
                }
                let ended = self.arm_body(body, dst.clone())?;
                let stmt = self.close(ended);
                let state = std::mem::replace(&mut self.deferred, before.clone());
                if !ended {
                    after.push(state);
                }
                arms.push(Arm {
                    variant: v.name.clone(),
                    binds,
                    body: stmt,
                });
            }
        }
        self.deferred = meet(after).unwrap_or(before);
        // in the order the enum declares its variants
        arms.sort_by_key(|a| adt.variants.iter().position(|v| v.name == a.variant));
        self.emit(Stmt::CaseE(o, arms));
        Ok(())
    }

    fn arm_body(&mut self, body: Node<'a>, dst: Option<Place>) -> R<bool> {
        let ty = self.ty_of(body)?;
        if matches!(self.tys.kind(ty), Kind::Never) {
            self.effect(body)?;
            return Ok(true);
        }
        match dst {
            Some(dst) => self.compute_into(body, dst)?,
            None => self.effect(body)?,
        }
        Ok(false)
    }

    fn label(&mut self) -> String {
        let l = format!("L{}", self.loops.len());
        self.loops.push((l.clone(), self.scopes.len()));
        l
    }

    /// `loop { body }`: the body, then `continue`.
    fn loop_expr(&mut self, e: Node<'a>) -> R<()> {
        let body = e
            .child(K::Block)
            .ok_or_else(|| ny(e.span(), "here", "this `loop`"))?;
        let label = self.label();
        self.open();
        let v = self.block_value(body)?;
        let mut stmt = self.close(v.is_none());
        if v.is_some()
            && let Stmt::Block(stmts) = &mut stmt
        {
            stmts.push(Stmt::Cont(label.clone()));
        }
        self.loops.pop();
        self.emit(Stmt::Loop(label, Box::new(stmt)));
        Ok(())
    }

    /// `while c { body }`: a `loop` that tests `c` and breaks.
    fn while_expr(&mut self, e: Node<'a>) -> R<()> {
        let cond = exprs(e)
            .into_iter()
            .find(|c| c.kind() != K::Block)
            .ok_or_else(|| ny(e.span(), "here", "this `while`"))?;
        let body = e
            .child(K::Block)
            .ok_or_else(|| ny(e.span(), "here", "this `while`"))?;
        let label = self.label();
        self.open();
        let c = self.operand(cond)?;
        // the test's own locals end before the loop goes on or leaves
        let test: Vec<Stmt> = self
            .scopes
            .last()
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .rev()
            .map(Stmt::End)
            .collect();
        let mut leave = test.clone();
        leave.push(Stmt::Brk(label.clone()));
        if let Some(s) = self.scopes.last_mut() {
            s.clear();
        }
        self.emit(Stmt::Ite(
            c,
            Box::new(Stmt::Block(test)),
            Box::new(Stmt::Block(leave)),
        ));
        self.open();
        let v = self.block_value(body)?;
        let inner = self.close(v.is_none());
        self.emit(inner);
        if v.is_some() {
            self.emit(Stmt::Cont(label.clone()));
        }
        let stmt = self.close(true);
        self.loops.pop();
        self.emit(Stmt::Loop(label, Box::new(stmt)));
        Ok(())
    }
}
