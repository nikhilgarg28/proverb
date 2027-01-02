//! Check the order of typed fragments once. A loop that only appends
//! to its accumulators produces one run per accumulator, keeping every
//! append in iteration order. Reading a changing accumulator would
//! require executing the loop and is not eligible for this lowering.

use super::*;

fn variable(uses: &Uses, path: Node<'_>) -> Option<u32> {
    if path.kind() != K::PathExpr || segment(path)?.child(K::GenericArgs).is_some() {
        return None;
    }
    let Def::Local(l) = binding(uses, path)? else {
        return None;
    };
    (l.kind == LocalKind::Let).then_some(l.decl)
}

impl Kind {
    fn language_item(self) -> Option<&'static str> {
        match self {
            Self::Fields => Some("macros.fields"),
            Self::Variants => Some("macros.variants"),
            Self::Items => Some("macros.items"),
            Self::One(_) => None,
        }
    }

    fn concatenate<'a>(self, mut a: Pieces<'a>, b: Pieces<'a>) -> Option<Pieces<'a>> {
        self.language_item()?;
        a.extend(b);
        // Reject repeated references before copying this value again.
        let mut origins = FastSet::default();
        let mut names = FastSet::default();
        for p in &a {
            if !origins.insert(p.origin()) {
                return None;
            }
            if let Piece::Fixed(h) = p
                && h.receiver.is_none()
                && !names.insert((h.decl.kind() == K::FnItem, &h.parts))
            {
                return None;
            }
        }
        Some(a)
    }
}

impl<'a> Scope<'a, '_> {
    pub(super) fn read(&self, path: Node<'_>) -> Option<&Value<'a>> {
        let value = self.locals.get(&variable(self.uses, path)?)?;
        (self.iteration.is_none() || !value.mutable).then_some(value)
    }

    fn value(&self, ty: Kind, expr: Node<'a>, widen: bool) -> Option<Pieces<'a>> {
        match expr.kind() {
            K::TemplateExpr => self.entries(ty, expr, self.iteration),
            K::PathExpr => {
                let v = self.read(expr)?;
                (ty == v.ty || (widen && ty.accepts(v.ty))).then(|| v.pieces.clone())
            }
            K::CallExpr => {
                let (path, args) = operands(expr)?;
                if args.kind() != K::Args
                    || args.children().any(|n| !n.is_token())
                    || path.kind() != K::PathExpr
                    || path.child(K::ColonColon).is_none()
                {
                    return None;
                }
                let (category, method) = operands(path)?;
                let owner = category.only_child()?;
                let Some(Def::Item(id)) = self.uses.def(owner.index()) else {
                    return None;
                };
                (category.kind() == K::PathSeg
                    && method.kind() == K::PathSeg
                    && self.world.is_lang(id, ty.language_item()?)
                    && matches!(binding(self.uses, path), Some(Def::Member))
                    && method.only_child()?.text(self.text) == "new")
                    .then(Vec::new)
            }
            K::BinExpr if expr.child(K::Plus).is_some() => {
                let (a, b) = operands(expr)?;
                ty.concatenate(self.value(ty, a, false)?, self.value(ty, b, true)?)
            }
            _ => None,
        }
    }

    pub(super) fn length(&self, expr: Node<'_>) -> Option<functions::Modes> {
        let Input::Function(input) = self.input else {
            return None;
        };
        if let Some(id) = variable(self.uses, expr) {
            return self.lengths.get(&id).copied();
        }
        input.length(self.world, self.uses, self.text, expr)
    }

    fn bind(&mut self, stmt: Node<'a>) -> Option<()> {
        let mut nodes = stmt.children().filter(|n| !n.is_token());
        let pat = nodes.next()?;
        let binder = pat.child(K::Ident)?;
        let first = nodes.next()?;
        if pat.kind() == K::IdentPat
            && pat.only_child().is_some()
            && let Some(length) = self.length(first)
            && nodes.next().is_none()
        {
            self.lengths.insert(binder.index(), length);
            return Some(());
        }
        let ty = Kind::of(self.world, self.uses, first)?;
        let expr = nodes.next()?;
        let mutable = pat.child(K::Mut).is_some();
        if pat.kind() != K::IdentPat
            || pat
                .children()
                .any(|n| !matches!(n.kind(), K::Mut | K::Ident))
            || nodes.next().is_some()
            || mutable && (ty.language_item().is_none() || self.iteration.is_some())
        {
            return None;
        }
        let pieces = self.value(ty, expr, false)?;
        self.locals.insert(
            binder.index(),
            Value {
                ty,
                pieces,
                mutable,
            },
        );
        Some(())
    }

    fn assignment(&self, expr: Node<'a>) -> Option<(u32, Pieces<'a>)> {
        let append = expr.child(K::PlusEq).is_some();
        if expr.kind() != K::AssignExpr
            || !append && (self.iteration.is_some() || expr.child(K::Eq).is_none())
        {
            return None;
        }
        let (lhs, rhs) = operands(expr)?;
        let at = variable(self.uses, lhs)?;
        let value = self.locals.get(&at)?;
        if !value.mutable {
            return None;
        }
        Some((at, self.value(value.ty, rhs, append)?))
    }

    fn accumulate(&mut self, expr: Node<'a>) -> Option<()> {
        let binding = self.loop_binding(expr)?;
        if expr
            .children()
            .any(|n| !n.is_token() && !matches!(n.kind(), K::IdentPat | K::FieldExpr | K::Block))
            || expr.children().filter(|n| n.kind() == K::Block).count() != 1
        {
            return None;
        }
        self.iteration = Some(binding);
        let mut writes = BTreeMap::<u32, Pieces>::new();
        for stmt in expr.child(K::Block)?.children().filter(|n| !n.is_token()) {
            match stmt.kind() {
                K::LetStmt => self.bind(stmt)?,
                K::ExprStmt if stmt.child(K::Semi).is_some() => {
                    let (at, rhs) = self.assignment(one(stmt)?)?;
                    writes.entry(at).or_default().extend(rhs);
                }
                _ => return None,
            }
        }
        self.iteration = None;
        for (at, pieces) in writes {
            let dest = self.locals.get_mut(&at)?;
            let body = dest
                .ty
                .concatenate(Vec::new(), pieces)?
                .into_iter()
                .map(Piece::fixed)
                .collect::<Option<Outputs>>()?;
            dest.pieces.push(Piece::Each {
                at: expr.index(),
                source: binding.source,
                body: body.into(),
            });
        }
        Some(())
    }

    fn early_error(&self, expr: Node<'a>) -> Option<fallible::Refusal> {
        let (condition, body) = operands(expr)?;
        if body.kind() != K::Block {
            return None;
        }
        let stmt = one(body)?;
        let exit = one(stmt)?;
        if stmt.kind() != K::ExprStmt || exit.kind() != K::ReturnExpr {
            return None;
        }
        let fallible::Outcome::Error(error) =
            fallible::constructor(self.world, self.uses, one(exit)?)?
        else {
            return None;
        };
        fallible::Refusal::read(
            self.world,
            self.uses,
            self.input,
            self.text,
            error,
            Some(condition),
        )
    }

    pub(super) fn program(
        &mut self,
        block: Node<'a>,
        result: Kind,
        fallible: bool,
    ) -> Option<Definition<'a>> {
        let mut refusals = vec![];
        let mut statements = block.children().filter(|c| !c.is_token()).peekable();
        while let Some(stmt) = statements.next() {
            if stmt.kind() == K::LetStmt {
                self.bind(stmt)?;
                continue;
            }
            if stmt.kind() != K::ExprStmt {
                return None;
            }
            let expr = one(stmt)?;
            if statements.peek().is_none()
                && (stmt.child(K::Semi).is_none() || fallible && expr.kind() == K::ReturnExpr)
            {
                let pieces = if fallible {
                    let tail = if expr.kind() == K::ReturnExpr {
                        one(expr)?
                    } else {
                        expr
                    };
                    match fallible::constructor(self.world, self.uses, tail)? {
                        fallible::Outcome::Success(value) if value.kind() == K::PathExpr => {
                            self.value(result, value, false)?
                        }
                        fallible::Outcome::Error(error) => {
                            refusals.push(fallible::Refusal::read(
                                self.world, self.uses, self.input, self.text, error, None,
                            )?);
                            vec![]
                        }
                        _ => return None,
                    }
                } else {
                    self.value(result, expr, false)?
                };
                return Some(Definition {
                    input: self.input,
                    outputs: pieces
                        .into_iter()
                        .map(Piece::fixed)
                        .collect::<Option<_>>()?,
                    refusals,
                });
            }
            if fallible && expr.kind() == K::IfExpr {
                refusals.push(self.early_error(expr)?);
            } else if expr.kind() == K::ForExpr {
                self.accumulate(expr)?;
            } else {
                let (at, rhs) = self.assignment(expr)?;
                let dest = self.locals.get_mut(&at)?;
                dest.pieces = if expr.child(K::PlusEq).is_some() {
                    dest.ty.concatenate(std::mem::take(&mut dest.pieces), rhs)?
                } else {
                    rhs
                };
            }
        }
        None
    }
}
