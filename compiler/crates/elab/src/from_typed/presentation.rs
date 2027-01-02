//! Construct ordinary, checked calls for two record presentations.
//! This pass only proposes terms. Field reads, record constructors,
//! both inverse laws and each image obligation are checked on replay.
use super::{Body, Frame, R, c, declared, logic, t};
use c::TmTree as Term;
use std::sync::Arc;

/// A caller which names the structural relation for this pair relies on
/// that contract. In particular the postcondition of coerce_with is an
/// equation, and cannot stand in for a proof of same_parts.
fn structural_contract(d: &t::TypedDecl, src: t::TyId, dst: t::TyId) -> bool {
    use super::visit::Visit;
    struct Uses<'a> {
        decl: &'a t::TypedDecl,
        pair: [t::TyId; 2],
        found: bool,
    }
    impl<'a> Visit<'a> for Uses<'a> {
        fn tree(&self) -> &'a t::TypedDecl {
            self.decl
        }
        fn ty(&mut self, _: t::TyId) {}
        fn unread(&mut self) {}
        fn call(&mut self, f: &'a t::Callee) {
            if f.types == self.pair
                && matches!(
                    self.decl.path_of(f.item),
                    "foundation::mem::coerces"
                        | "foundation::mem::takes"
                        | "foundation::mem::same_parts"
                )
            {
                self.found = true;
            }
        }
    }
    let mut uses = Uses {
        decl: d,
        pair: [src, dst],
        found: false,
    };
    uses.exprs(&d.terms);
    uses.found
}

fn visible(seal: Option<&str>, module: &str) -> bool {
    seal.is_none_or(|owner| {
        !owner.is_empty()
            && (module == owner
                || module
                    .strip_prefix(owner)
                    .is_some_and(|s| s.starts_with("::")))
    })
}

struct End {
    shape: c::ShapeTree,
    // A scalar is its own sole component.
    scalar: bool,
    wrapper: bool,
    fields: Vec<(String, c::Ty)>,
}

impl End {
    fn get(&self, i: usize, x: &Term) -> Term {
        if self.scalar {
            return x.clone();
        }
        Term::Field {
            t: Arc::new(x.clone()),
            f: self.fields[i].0.clone(),
        }
    }
}

struct Array {
    elem: Pair,
    types: Vec<c::Ty>,
    maps: [Term; 2],
}

impl Array {
    /// An element that holds an array itself has no round trip by
    /// computation. Prove its laws for every element first.
    fn prepare(&self, body: &mut Body<'_>, reverse: bool) -> R<()> {
        if !self.elem.needs_lift() {
            return Ok(());
        }
        let ty = &self.types[usize::from(reverse)];
        let x = Term::Bound { i: 0 };
        self.elem
            .replacements(body, self.elem.side(reverse), ty, &x, reverse)?;
        self.elem.lift(body, &self.types[0], false)?;
        self.elem.lift(body, &self.types[1], true)
    }
}

fn lambda(domain: &End, body: Term) -> Term {
    Term::Lam {
        domain: Arc::new(logic::shape_type(domain.shape.clone())),
        body: Arc::new(body),
    }
}

struct Pair {
    array: Option<Box<Array>>,
    left: End,
    right: End,
    children: Vec<Option<Pair>>,
}

impl Pair {
    fn build(&self, x: &Term, reverse: bool) -> Term {
        if let Some(arr) = &self.array {
            return c::tree::apps(
                arr.maps[usize::from(reverse)].clone(),
                [x.clone(), arr.elem.map(reverse)],
            );
        }
        let (a, b) = if reverse {
            (&self.right, &self.left)
        } else {
            (&self.left, &self.right)
        };
        let mut values: Vec<_> = self
            .children
            .iter()
            .enumerate()
            .map(|(i, child)| {
                let v = a.get(i, x);
                match child {
                    None => v,
                    Some(p) => p.build(&v, reverse),
                }
            })
            .collect();
        if b.scalar {
            return values.pop().expect("a scalar has one component");
        }
        Term::Record {
            s: b.shape.clone().into(),
            values,
        }
    }

    fn map(&self, reverse: bool) -> Term {
        let from = if reverse { &self.right } else { &self.left };
        Term::Lam {
            domain: Arc::new(logic::shape_type(from.shape.clone())),
            body: Arc::new(self.build(&Term::Bound { i: 0 }, reverse)),
        }
    }

    fn side(&self, reverse: bool) -> &End {
        if reverse { &self.right } else { &self.left }
    }

    fn needs_lift(&self) -> bool {
        self.array.is_some() || self.children.iter().flatten().any(Self::needs_lift)
    }

    // At each step, previously proved fields have already made the round
    // trip. All later fields are still projections of the original value.
    fn lift(&self, body: &mut Body<'_>, ty: &c::Ty, reverse: bool) -> R<()> {
        let from = self.side(reverse);
        for (i, child) in self.children.iter().enumerate() {
            let Some(p) = child else { continue };
            if !p.needs_lift() {
                continue;
            }
            let field = p.side(reverse);
            let x = Term::Bound { i: 0 };
            let get = lambda(from, from.get(i, &x));
            let values = self
                .children
                .iter()
                .enumerate()
                .map(|(j, c)| {
                    if i == j {
                        return x.clone();
                    }
                    let v = from.get(j, &Term::Bound { i: 1 });
                    if j < i
                        && let Some(q) = c
                        && q.needs_lift()
                    {
                        return q.build(&q.build(&v, reverse), !reverse);
                    }
                    v
                })
                .collect();
            let put = lambda(
                from,
                lambda(
                    field,
                    Term::Record {
                        s: from.shape.clone().into(),
                        values,
                    },
                ),
            );
            let change = lambda(field, p.build(&p.build(&x, reverse), !reverse));
            body.prove_fields(
                "lift_roundtrip",
                vec![ty.clone(), from.fields[i].1.clone()],
                &[get, put, change],
                2,
                1,
            )?;
        }
        Ok(())
    }

    /// Both facts range over every value of `root`, including fields not
    /// involved in this child projection. `reverse` starts at the target.
    fn replacements(
        &self,
        body: &mut Body<'_>,
        root: &End,
        ty: &c::Ty,
        x: &Term,
        reverse: bool,
    ) -> R<()> {
        let order = |a: &c::Ty, b: &c::Ty| match reverse {
            true => [b.clone(), a.clone()],
            false => [a.clone(), b.clone()],
        };
        if let Some(arr) = &self.array {
            arr.prepare(body, reverse)?;
            let [a, b, len] = &arr.types[..] else {
                unreachable!("an array has two element types and a length")
            };
            let [a, b] = order(a, b);
            body.prove_fields(
                "array_replacements",
                vec![ty.clone(), a, b, len.clone()],
                &[
                    lambda(root, x.clone()),
                    arr.elem.map(reverse),
                    arr.elem.map(!reverse),
                ],
                4,
                4,
            )?;
            return Ok(());
        }
        for (i, child) in self.children.iter().enumerate() {
            let Some(pair) = child else { continue };
            let v = self.side(reverse).get(i, x);
            pair.replacements(body, root, ty, &v, reverse)?;
            let y = pair.build(&v, reverse);
            let [a, b] = order(&self.left.fields[i].1, &self.right.fields[i].1);
            body.prove_fields(
                "replacement_images",
                vec![ty.clone(), a, b],
                &[lambda(root, v), lambda(root, y)],
                2,
                2,
            )?;
        }
        Ok(())
    }

    fn images(&self, body: &mut Body<'_>, x: &Term, a: &c::Ty, b: &c::Ty) -> R<()> {
        if let Some(arr) = &self.array {
            arr.prepare(body, false)?;
            return body
                .prove_fields(
                    "array_presentation",
                    arr.types.clone(),
                    &[x.clone(), arr.elem.map(false), arr.elem.map(true)],
                    4,
                    4,
                )
                .map(|_| ());
        }

        for (i, child) in self.children.iter().enumerate() {
            let Some(pair) = child else { continue };
            let v = self.left.get(i, x);

            let y = pair.build(&v, false);
            let a = &self.left.fields[i].1;
            let b = &self.right.fields[i].1;
            pair.images(body, &v, a, b)?;
            body.image_fact(a, b, &v, &y)?;
            body.image_fact(b, a, &y, &v)?;
        }
        if self.needs_lift() {
            self.lift(body, a, false)?;
            self.lift(body, b, true)?;
        }
        Ok(())
    }
}

impl Body<'_> {
    fn endpoint(&mut self, ty: &c::Ty, actual: Option<t::TyId>) -> Option<End> {
        let c::Ty::Named { name, .. } = ty else {
            if c::protection::treatment(ty) != c::protection::Treatment::Data {
                return None;
            }
            return Some(End {
                shape: self.tys.core_shape(self.at, "", ty, &[], &[]).ok()?,
                scalar: true,
                wrapper: false,
                fields: vec![(String::new(), ty.clone())],
            });
        };
        let d = declared(&self.tys.env.adts.0, name)?;
        if !d.fixed_layout
            || d.c_abi
            || d.linear
            || !d.plain
            || d.phantom
            || d.drop.is_some()
            || !visible(d.sealed.as_deref(), &self.tys.d.module)
            || !d.proofs.is_empty()
            || d.align.is_some()
        {
            return None;
        }
        let shape = match actual {
            Some(id) => self.tys.snapshot_shape(self.at, id),
            None => self.tys.core_shape(self.at, name, ty, &[], &[]),
        }
        .ok()?;
        let wrapper = d.coerce_field.is_some();
        let fields = self.fields_of(ty).ok()?;
        Some(End {
            shape,
            scalar: false,
            wrapper,
            fields,
        })
    }

    fn presentations(
        &mut self,
        a: &c::Ty,
        b: &c::Ty,
        fuel: &mut usize,
        actual: Option<(t::TyId, t::TyId)>,
    ) -> Option<Pair> {
        *fuel = fuel.checked_sub(1)?;
        if let (c::Ty::Array { elem: t, len }, c::Ty::Array { elem: u, len: m }) = (a, b) {
            if len != m || !matches!(len, c::Len::Lit { .. }) {
                return None;
            }
            let elem = self.presentations(t, u, fuel, None)?;
            let array_end = |ty| {
                Some(End {
                    shape: self.tys.core_shape(self.at, "", ty, &[], &[]).ok()?,
                    scalar: false,
                    wrapper: false,
                    fields: vec![],
                })
            };
            let mapper = |x: &c::Ty, y: &c::Ty| {
                self.tys.field_mapper(
                    self.at,
                    "foundation::mem::map_array",
                    [x.clone(), y.clone()],
                    len,
                )
            };
            return Some(Pair {
                left: array_end(a)?,
                right: array_end(b)?,
                children: vec![],
                array: Some(Box::new(Array {
                    elem,
                    types: vec![
                        (**t).clone(),
                        (**u).clone(),
                        c::Ty::Const { arg: len.clone() },
                    ],
                    maps: [mapper(t, u)?, mapper(u, t)?],
                })),
            });
        }
        let left = self.endpoint(a, actual.map(|x| x.0))?;
        let right = self.endpoint(b, actual.map(|x| x.1))?;
        if (left.scalar && !right.wrapper)
            || (right.scalar && !left.wrapper)
            || left.fields.len() != right.fields.len()
        {
            return None;
        }
        let mut children = Vec::new();
        for ((_, t), (_, u)) in left.fields.iter().zip(&right.fields) {
            if matches!(t, c::Ty::Logical { .. }) || matches!(u, c::Ty::Logical { .. }) {
                return None;
            }
            children.push(if t == u {
                None
            } else {
                Some(self.presentations(t, u, fuel, None)?)
            });
        }
        Some(Pair {
            array: None,
            left,
            right,
            children,
        })
    }

    fn slice_snapshot(&self, elem: &End) -> Term {
        c::tree::slice_ty(
            self.tys.env.pointer_width,
            self.tys.elems(logic::shape_type(elem.shape.clone())),
        )
    }

    /// The number of elements of a slice snapshot, as a function.
    fn slice_count(&self, elem: &End) -> Term {
        let ty = self.tys.elems(logic::shape_type(elem.shape.clone()));
        let xs = c::tree::slice_list(self.tys.env.pointer_width, ty.clone(), Term::Bound { i: 0 });
        Term::Lam {
            domain: self.slice_snapshot(elem).into(),
            body: c::tree::list_len(ty, xs).into(),
        }
    }

    /// The builder of a whole slice from the builder of its elements.
    fn slice_builder(&self, elems: [t::TyId; 2], pair: &Pair, reverse: bool) -> Option<Term> {
        let mapper = self
            .tys
            .slice_mapper(self.at, "foundation::mem::map_items", elems)?;
        Some(Term::Lam {
            domain: self.slice_snapshot(pair.side(reverse)).into(),
            body: c::tree::apps(mapper, [Term::Bound { i: 0 }, pair.map(reverse)]).into(),
        })
    }

    fn image_fact(&mut self, a: &c::Ty, b: &c::Ty, x: &Term, y: &Term) -> R<()> {
        self.prove_fields(
            "certify_image",
            vec![a.clone(), b.clone()],
            &[x.clone(), y.clone()],
            1,
            1,
        )
        .map(|_| ())
    }

    fn prove_fields(
        &mut self,
        name: &str,
        types: Vec<c::Ty>,
        indices: &[Term],
        needs: usize,
        gives: usize,
    ) -> R<Vec<String>> {
        let names: Vec<_> = (0..gives).map(|_| self.fresh("image")).collect();
        let u = self.temp(c::Ty::unit());
        let r = c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn {
                    g: format!("foundation::mem::{name}").into(),
                },
                types: types.into(),
                indices: indices.iter().map(|x| self.id(x)).collect(),
                evidence: vec![].into(),
            },
            args: vec![],
            largs: (0..needs)
                .map(|_| c::LArg::Term { t: self.hole() })
                .collect(),
            binds: names.clone(),
            apart: vec![],
        };
        self.push(Frame::Assign {
            value: self.at,
            p: c::Place::Loc { x: u.clone() },
            r,
        });
        self.end(&u)?;
        Ok(names)
    }

    pub(super) fn present(
        &mut self,
        callee: &t::Callee,
        needs: &[t::Entry],
        f: &mut c::Target,
        args: &[c::Arg],
        largs: &mut Vec<c::LArg>,
        binds: &mut Vec<String>,
    ) -> R<Option<SliceProjection>> {
        let c::Callee::Fn { g } = &f.callee else {
            return Ok(None);
        };
        let Some((owner, method)) = g.rsplit_once("::") else {
            return Ok(None);
        };
        if !owner
            .strip_prefix("foundation::mem::impl#")
            .is_some_and(|id| !id.contains("::"))
            || !needs.iter().all(|q| matches!(q, t::Entry::Hole))
        {
            return Ok(None);
        }
        let (op, count) = match method {
            "coerce" => ("foundation::mem::coerce_with", 4),
            "coerce_mut" => ("foundation::mem::view_mut_iso", 5),
            "coerce_ref" => ("foundation::mem::coerce_ref_with", 5),
            _ => return Ok(None),
        };
        let [src, dst] = callee.types[..] else {
            return Ok(None);
        };
        let [a, b] = &f.types[..] else {
            return Ok(None);
        };
        if a == b || !f.indices.is_empty() || !f.evidence.is_empty() || binds.len() != 1 {
            return Ok(None);
        }
        // A named proof output has the structural method's declared
        // proposition. A builder equation is not a replacement for it.
        if !callee.outputs.is_empty() {
            return Ok(None);
        }
        // A sequence of transparent wrappers promises equations at
        // every index. A whole-array builder alone cannot supply them.
        if let (c::Ty::Array { elem: t, .. }, c::Ty::Array { elem: u, .. }) = (a, b) {
            for mut ty in [t, u] {
                while let c::Ty::Array { elem, .. } = &**ty {
                    ty = elem;
                }
                let c::Ty::Named { name, .. } = &**ty else {
                    return Ok(None);
                };
                if declared(&self.tys.env.adts.0, name).is_none_or(|d| d.coerce_field.is_some()) {
                    return Ok(None);
                }
            }
        }
        let p = match args {
            [
                c::Arg::Val {
                    o: c::Operand::Move { p } | c::Operand::Copy { p },
                },
            ]
            | [c::Arg::Shr { p } | c::Arg::Mut { p }] => p,
            _ => return Ok(None),
        };
        // A slice loan needs the original count, even for empty
        // elements. Ask Foundation to project the actual bounded
        // snapshot. Replay still checks the two slice layouts.
        if method == "coerce_ref"
            && let (c::Ty::Slice { elem: t }, c::Ty::Slice { elem: u }) = (a, b)
            && let Some(pair) = self.presentations(u, t, &mut 128, None)
            && !structural_contract(self.tys.d, src, dst)
            && let (t::Ty::Slice(left), t::Ty::Slice(right)) =
                (self.tys.d.ty(src), self.tys.d.ty(dst))
            && let Some(mapper) =
                self.tys
                    .slice_mapper(self.at, "foundation::mem::map_slice", [*left, *right])
            && let Some(x) = self.place_snapshot(p)
        {
            let x = self.capture_now(&x, self.at)?;
            let proof = self.prove_fields(
                "slice_limit",
                vec![(**t).clone()],
                std::slice::from_ref(&x),
                1,
                1,
            )?;
            let bound = Term::Var {
                x: proof[0].clone(),
            };
            let build = pair.map(true);
            let y = c::tree::apps(mapper, [x.clone(), build.clone(), bound.clone()]);
            pair.replacements(self, &pair.right, t, &Term::Bound { i: 0 }, true)?;
            if pair.needs_lift() {
                pair.lift(self, u, false)?;
                pair.lift(self, t, true)?;
            }
            let projected = SliceProjection {
                elements: vec![(**t).clone(), (**u).clone()],
                source: x.clone(),
                forward: build.clone(),
                inverse: pair.map(false),
            };
            self.prove_fields(
                "slice_presentation",
                vec![(**t).clone(), (**u).clone()],
                &[x, build, projected.inverse.clone(), y.clone()],
                6,
                3,
            )?;
            f.callee = c::Callee::Fn {
                g: "foundation::mem::view_preserving".into(),
            };
            f.indices = vec![
                self.id(&y),
                self.id(&self.slice_count(&pair.right)),
                self.id(&self.slice_count(&pair.left)),
            ]
            .into();
            *largs = (0..4).map(|_| c::LArg::Term { t: self.hole() }).collect();
            binds.push(self.fresh("count"));
            return Ok(Some(projected));
        }
        // An exclusive slice loan maps every replacement of the view back
        // to the owner. Its proofs range over slices of any length.
        if method == "coerce_mut"
            && let (c::Ty::Slice { elem: t }, c::Ty::Slice { elem: u }) = (a, b)
            && let Some(pair) = self.presentations(t, u, &mut 128, None)
            && !structural_contract(self.tys.d, src, dst)
            && let (t::Ty::Slice(left), t::Ty::Slice(right)) =
                (self.tys.d.ty(src), self.tys.d.ty(dst))
            && let Some(read) = self.slice_builder([*left, *right], &pair, false)
            && let Some(write) = self.slice_builder([*right, *left], &pair, true)
        {
            pair.replacements(self, &pair.right, u, &Term::Bound { i: 0 }, true)?;
            if pair.needs_lift() {
                pair.lift(self, t, false)?;
                pair.lift(self, u, true)?;
            }
            let view = Term::Lam {
                domain: self.slice_snapshot(&pair.right).into(),
                body: Term::Bound { i: 0 }.into(),
            };
            self.prove_fields(
                "slice_replacements",
                vec![b.clone(), (**u).clone(), (**t).clone()],
                &[view, pair.map(true), pair.map(false)],
                4,
                5,
            )?;
            f.callee = c::Callee::Fn {
                g: "foundation::mem::view_mut_preserving".into(),
            };
            f.indices = vec![
                self.id(&read),
                self.id(&write),
                self.id(&self.slice_count(&pair.left)),
                self.id(&self.slice_count(&pair.right)),
            ]
            .into();
            // The count at entry. The release states its own facts.
            binds.push(self.fresh("count"));
            *largs = (0..6).map(|_| c::LArg::Term { t: self.hole() }).collect();
            return Ok(None);
        }
        let Some(pair) = self.presentations(a, b, &mut 128, Some((src, dst))) else {
            return Ok(None);
        };
        if structural_contract(self.tys.d, src, dst) {
            return Ok(None);
        }
        if method == "coerce_mut" {
            pair.replacements(self, &pair.right, b, &Term::Bound { i: 0 }, true)?;
            if pair.needs_lift() {
                pair.lift(self, a, false)?;
                pair.lift(self, b, true)?;
            }
        } else {
            let Some(x) = self.place_snapshot(p) else {
                return Ok(None);
            };
            let x = self.capture_now(&x, self.at)?;
            pair.images(self, &x, a, b)?;
        }
        f.callee = c::Callee::Fn { g: op.into() };
        f.indices = vec![self.id(&pair.map(false)), self.id(&pair.map(true))].into();
        *largs = (0..count)
            .map(|_| c::LArg::Term { t: self.hole() })
            .collect();
        if op != "foundation::mem::view_mut_iso" {
            binds.push(self.fresh("given"));
        }
        Ok(None)
    }
}

impl Body<'_> {
    /// A single transparent field needs no change to its interpretation.
    /// Reuse ordinary construction and projection. Core still checks the
    /// field's type, visibility and ownership at the place of use.
    fn sole_payload(&mut self, ty: &c::Ty, field: &c::Ty) -> Option<String> {
        let c::Ty::Named { name, indices, .. } = ty else {
            return None;
        };
        let d = declared(&self.tys.env.adts.0, name)?;
        if d.coerce_field != Some(0)
            || d.fields.len() != 1
            || !indices.is_empty()
            || !d.plain
            || d.linear
            || d.phantom
            || d.drop.is_some()
            || d.align.is_some()
            || !d.proofs.is_empty()
            || !visible(d.sealed.as_deref(), &self.tys.d.module)
        {
            return None;
        }
        let (f, payload) = self.fields_of(ty).ok()?.pop()?;
        (payload == *field).then_some(f)
    }

    /// An owned pattern can consume the outer obligation. No image
    /// fact is produced, and nothing permits opening a borrowed value.
    pub(super) fn rebuild_owned(
        &mut self,
        callee: &t::Callee,
        needs: &[t::Entry],
        target: &c::Target,
        args: &[c::Arg],
        binds: &[String],
    ) -> R<Option<c::RVal>> {
        let c::Callee::Fn { g } = &target.callee else {
            return Ok(None);
        };
        let explicit = g == "foundation::mem::reinterpret";
        if !explicit
            && !g
                .strip_prefix("foundation::mem::impl#")
                .and_then(|n| n.strip_suffix("::coerce"))
                .is_some_and(|id| !id.contains("::"))
        {
            return Ok(None);
        }
        let [src, dst] = callee.types[..] else {
            return Ok(None);
        };
        let [a, b] = &target.types[..] else {
            return Ok(None);
        };
        if !needs.iter().all(|q| matches!(q, t::Entry::Hole))
            || a == b
            || !target.evidence.is_empty()
            || binds.len() != 1
            || target.indices.len() != usize::from(explicit)
        {
            return Ok(None);
        }
        if !explicit
            && callee.outputs.is_empty()
            && let [c::Arg::Val { o }] = args
        {
            if let Some(f) = self.sole_payload(b, a)
                && !structural_contract(self.tys.d, src, dst)
            {
                return Ok(Some(c::RVal::Struct {
                    ty: b.clone(),
                    fields: vec![(f, o.clone())],
                    logical: vec![],
                }));
            }
            if let c::Operand::Copy { p } | c::Operand::Move { p } = o
                && let Some(f) = self.sole_payload(a, b)
                && !structural_contract(self.tys.d, src, dst)
            {
                let whole = p.clone();
                let p = c::Place::Field {
                    p: Box::new(whole.clone()),
                    f,
                };
                let o = if self.copy(b) {
                    c::Operand::Copy { p }
                } else if matches!(o, c::Operand::Move { .. }) {
                    // The operand already left the wrapper in flow. Its
                    // field moves out of the opened value.
                    self.push(Frame::Unpack { p: whole });
                    c::Operand::Move { p }
                } else {
                    return Ok(None);
                };
                return Ok(Some(c::RVal::Use { o }));
            }
        }
        let [
            c::Arg::Val {
                o:
                    c::Operand::Move {
                        p: p @ c::Place::Loc { .. },
                    },
            },
        ] = args
        else {
            return Ok(None);
        };
        for ty in [a, b] {
            let c::Ty::Named { name, indices, .. } = ty else {
                return Ok(None);
            };
            let Some(d) = declared(&self.tys.env.adts.0, name) else {
                return Ok(None);
            };
            if !indices.is_empty()
                || !d.linear
                || !d.fixed_layout
                || d.c_abi
                || d.phantom
                || d.drop.is_some()
                || d.align.is_some()
                || !visible(d.sealed.as_deref(), &self.tys.d.module)
                || !d.proofs.is_empty()
                || d.coerce_field.is_some()
            {
                return Ok(None);
            }
        }
        if structural_contract(self.tys.d, src, dst) {
            return Ok(None);
        }
        let mut input = self.fields_of(a)?;
        // A directional move may forget a trailing logical history.
        // Retain the exact ordinal and type of every protected field.
        if explicit {
            while matches!(
                input.last(),
                Some((
                    _,
                    c::Ty::Logical {
                        ty: c::LogicalTy::Ty { .. },
                        ..
                    }
                ))
            ) {
                input.pop();
            }
        }
        let output = self.fields_of(b)?;
        if output.is_empty()
            || output
                .iter()
                .any(|(_, t)| matches!(t, c::Ty::Logical { .. }))
            || !input
                .iter()
                .map(|(_, t)| t)
                .eq(output.iter().map(|(_, t)| t))
        {
            return Ok(None);
        }
        if explicit {
            // Check the requested result before consuming the source.
            // It must be exactly what the field-by-field move constructs.
            let Some(x) = self.place_snapshot(p) else {
                return Ok(None);
            };
            let shape = self.tys.snapshot_shape(self.at, dst)?;
            let y = c::tree::tree(self.st, target.indices[0]);
            let built = Term::Record {
                s: shape.clone().into(),
                values: input
                    .iter()
                    .map(|(f, _)| Term::Field {
                        t: Arc::new(x.clone()),
                        f: f.clone(),
                    })
                    .collect(),
            };
            let prop = self.id(&c::tree::eq(logic::shape_type(shape), built, y));
            let value = self.hole();
            self.let_known(binds[0].clone(), prop, value);
        }
        // Operand elaboration already marked the local consumed in
        // flow. Core checks the destructor and each field read on replay.
        self.push(Frame::Destruct { p: p.clone() });
        let fields = input
            .into_iter()
            .zip(output)
            .map(|((f, t), (name, _))| {
                let q = c::Place::Field {
                    p: Box::new(p.clone()),
                    f,
                };
                (
                    name,
                    if self.copy(&t) {
                        c::Operand::Copy { p: q }
                    } else {
                        c::Operand::Move { p: q }
                    },
                )
            })
            .collect();
        Ok(Some(c::RVal::Struct {
            ty: b.clone(),
            fields,
            logical: vec![],
        }))
    }
}

/// The actual shared loan is available only after HoldCall. Specialize
/// the indexed laws to that loan so callers need not unfold map_slice.
pub(super) struct SliceProjection {
    elements: Vec<c::Ty>,
    source: Term,
    forward: Term,
    inverse: Term,
}

impl SliceProjection {
    pub(super) fn apply(self, body: &mut Body<'_>, loan: &c::Place) -> R<()> {
        let Some(result) = body.place_snapshot(loan) else {
            return Ok(());
        };
        let result = body.capture_now(&result, body.at)?;
        body.prove_fields(
            "slice_projections",
            self.elements,
            &[self.source, result, self.forward, self.inverse],
            4,
            2,
        )?;
        Ok(())
    }
}
