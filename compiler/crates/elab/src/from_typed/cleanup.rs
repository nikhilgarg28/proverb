//! Choosing which variant to ask Core to prove at a cleanup. These are
//! hints only. A stale hint, including at a loop head, cannot authorize
//! either forgetting a value or reading an inactive payload.
use super::{BTreeSet, c, t};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Filled(BTreeSet<Vec<String>>);

fn path(p: &c::Place) -> Option<Vec<String>> {
    let mut fs = vec![];
    let root = super::field_path(p, &mut fs)?;
    Some(std::iter::once(root).chain(fs).map(str::to_owned).collect())
}

fn source(e: &t::Expr, names: &[String]) -> Option<Vec<String>> {
    use t::ExprKind as K;
    match &e.kind {
        K::Local(x) => Some(vec![names[x.0 as usize].clone()]),
        K::Use { place, .. } | K::Snap(place) | K::Model(place) => source(place, names),
        K::Field { base, field } => {
            let mut p = source(base, names)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

impl Filled {
    pub(super) fn entry(d: &t::TypedDecl, f: &t::FnDecl, names: &[String]) -> Self {
        let mut hints = Self::default();
        for need in &f.needs {
            if let t::Ty::Proof(prop) = d.ty(need.ty) {
                hints.fact(d.term(*prop), names);
            }
        }
        hints
    }

    fn fact(&mut self, e: &t::Expr, names: &[String]) {
        use t::ExprKind as K;
        let p = match &e.kind {
            K::Matches { scrutinee, pat, .. } if matches!(&pat.kind, t::PatKind::Variant {fields, ..} if fields.len() == 1) => {
                source(scrutinee, names)
            }
            K::LogicOp {
                op: t::LogicOp::StrictEq,
                args,
            } => match args.as_slice() {
                [a, b] if matches!(&b.kind, K::Variant {fields,..} if fields.len()==1) => {
                    source(a, names)
                }
                [a, b] if matches!(&a.kind, K::Variant {fields,..} if fields.len()==1) => {
                    source(b, names)
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(p) = p {
            self.0.insert(p);
        }
    }

    pub(super) fn at(&self, p: &c::Place) -> bool {
        !self.0.is_empty() && path(p).is_some_and(|p| self.0.contains(&p))
    }

    pub(super) fn common(flows: &[super::Flow]) -> Self {
        let Some((first, others)) = flows.split_first() else {
            return Self::default();
        };
        let mut hints = first.filled.clone();
        hints
            .0
            .retain(|p| others.iter().all(|f| f.filled.0.contains(p)));
        hints
    }

    // Keep paths relative to the value in transit. An empty path
    // denotes a full slot at the root of the value.
    fn read(&mut self, p: &c::Place, take: bool) -> Vec<Vec<String>> {
        if self.0.is_empty() {
            return vec![];
        }
        let Some(key) = path(p) else { return vec![] };
        let paths = self
            .0
            .range(key.clone()..)
            .take_while(|k| k.starts_with(&key))
            .map(|k| k[key.len()..].to_vec())
            .collect();
        if take {
            self.0.retain(|k| !k.starts_with(&key));
        }
        paths
    }

    fn assign(&mut self, p: &c::Place, paths: Vec<Vec<String>>) {
        if (!paths.is_empty() || !self.0.is_empty())
            && let Some(key) = path(p)
        {
            self.0.retain(|k| !k.starts_with(&key));
            self.0.extend(paths.into_iter().map(|rest| {
                let mut dest = key.clone();
                dest.extend(rest);
                dest
            }));
        }
    }

    fn operand(&mut self, o: &c::Operand) -> Vec<Vec<String>> {
        match o {
            c::Operand::Move { p } => self.read(p, true),
            c::Operand::Copy { p } => self.read(p, false),
            _ => vec![],
        }
    }

    pub(super) fn write(&mut self, dest: &c::Place, r: &c::RVal, constructed: bool) {
        use c::RVal as R;
        let paths = match r {
            R::Variant { .. } if constructed => vec![vec![]],
            R::Use { o } => self.operand(o),
            R::Replace { p, o } => {
                let old = self.read(p, true);
                let new = self.operand(o);
                self.assign(p, new);
                old
            }
            R::Call { f, args, .. } => {
                if let c::Callee::Fn { g } = &f.callee
                    && let Some(c::Arg::Mut { p }) = args.first()
                    && let Some(method) = g.as_str().strip_prefix("std::heap::Slot::")
                {
                    match method {
                        "write" => self.assign(p, vec![vec![]]),
                        "take" => self.assign(p, vec![]),
                        _ => {}
                    }
                }
                vec![]
            }
            R::Struct { fields, .. } if !self.0.is_empty() => {
                let mut paths = vec![];
                for (name, o) in fields {
                    for mut field in self.operand(o) {
                        field.insert(0, name.clone());
                        paths.push(field);
                    }
                }
                paths
            }
            _ => vec![],
        };
        self.assign(dest, paths);
    }
}

/// Prove the binding is dead before choosing a representation with no
/// array place. Fall back to the array whenever the visitor cannot tell.
fn unused(d: &t::TypedDecl, x: t::LocalId, rest: &[t::Stmt], tail: Option<&t::Expr>) -> bool {
    use super::visit::Visit;
    struct Reads<'a> {
        d: &'a t::TypedDecl,
        x: t::LocalId,
        used: bool,
        seen: BTreeSet<u32>,
    }
    impl<'a> Visit<'a> for Reads<'a> {
        fn tree(&self) -> &'a t::TypedDecl {
            self.d
        }
        fn ty(&mut self, id: t::TyId) {
            use t::Ty;
            if self.used || !self.seen.insert(id.0) {
                return;
            }
            match self.d.ty(id) {
                Ty::Proof(p) => self.expr(self.d.term(*p)),
                Ty::Adt { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
                    self.tys(args);
                    self.terms(indices);
                }
                Ty::Tuple(parts) | Ty::Dependent { parts, .. } => self.tys(parts),
                Ty::Array { elem, .. }
                | Ty::Ptr(elem)
                | Ty::Snap(elem)
                | Ty::Static(elem)
                | Ty::Slice(elem) => self.ty(*elem),
                Ty::Arrow { param, ret } => self.tys(&[*param, *ret]),
                Ty::FnPtr { .. } | Ty::ExternFn { .. } | Ty::Any { .. } | Ty::Closure(_) => {
                    self.unread()
                }
                _ => {}
            }
        }
        fn call(&mut self, c: &'a t::Callee) {
            self.tys(&c.types);
            self.exprs(&c.logical);
            self.exprs(c.agree.iter().map(|a| &a.term));
            self.impls(&c.impls);
            if !c.outputs.is_empty() {
                self.unread();
            }
        }
        fn local(&mut self, x: t::LocalId) {
            self.used |= self.x == x;
        }
        fn unread(&mut self) {
            self.used = true;
        }
    }
    let mut reads = Reads {
        d,
        x,
        used: false,
        seen: BTreeSet::new(),
    };
    reads.statements(rest);
    reads.exprs(tail);
    !reads.used
}

impl super::Body<'_> {
    /// Fuse construction with cleanup when no operation observes the array.
    /// Keep the individual owners live until the binding's normal exit.
    /// Nothing is moved out of an element place (core.check.move).
    pub(super) fn separate_repeat(
        &mut self,
        stmt: &t::Stmt,
        rest: &[t::Stmt],
        tail: Option<&t::Expr>,
    ) -> super::R<bool> {
        let t::Stmt::Let {
            pat,
            init: Some(e),
            els: None,
            name: None,
        } = stmt
        else {
            return Ok(false);
        };
        let t::ExprKind::Repeat {
            value,
            len: t::LenKey::Lit(n),
            fresh,
        } = &e.kind
        else {
            return Ok(false);
        };
        if self.ended() || e.role != t::Role::Runtime || self.source_use(e.node).is_some() {
            return Ok(false);
        }
        let elem = self.ty(value)?;
        if self.plain(&elem)
            || !(*fresh
                || matches!(&value.kind, t::ExprKind::Variant {fields,..} if fields.is_empty())
                    && self.slot_variants(&elem).is_some())
        {
            return Ok(false);
        }
        let immediate = match pat.kind {
            t::PatKind::Wild => true,
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } if !self.locals[local.0 as usize].opaque_linear
                && unused(self.tys.d, local, rest, tail) =>
            {
                false
            }
            _ => return Ok(false),
        };
        self.at = pat.node;
        let depth = self.seg.flow.scope.len();
        for _ in 0..*n {
            let x = self.fresh("element");
            self.declare_with(&x, (value.node, value.ty), value, pat.node)?;
            if self.ended() {
                return Ok(true);
            }
        }
        // Scope exits walk locals backwards, arrays forwards.
        self.seg.flow.scope[depth..].reverse();
        if immediate {
            self.end_block(depth)?;
        }
        Ok(true)
    }
}
