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

    fn images(&self, body: &mut Body<'_>, x: &Term, a: &c::Ty, b: &c::Ty) -> R<()> {
        if let Some(arr) = &self.array {
            return body.prove_fields(
                "array_presentation",
                arr.types.clone(),
                &[x.clone(), arr.elem.map(false), arr.elem.map(true)],
                4,
                4,
            );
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
            || d.sealed.as_deref().is_some_and(|owner| {
                let module = self.tys.d.module.as_str();
                owner.is_empty()
                    || (module != owner
                        && !module
                            .strip_prefix(owner)
                            .is_some_and(|s| s.starts_with("::")))
            })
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
            if elem.needs_lift() {
                return None;
            }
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

    fn image_fact(&mut self, a: &c::Ty, b: &c::Ty, x: &Term, y: &Term) -> R<()> {
        self.prove_fields(
            "certify_image",
            vec![a.clone(), b.clone()],
            &[x.clone(), y.clone()],
            1,
            1,
        )
    }

    fn prove_fields(
        &mut self,
        name: &str,
        types: Vec<c::Ty>,
        indices: &[Term],
        needs: usize,
        gives: usize,
    ) -> R<()> {
        let u = self.temp(c::Ty::unit());
        let r = c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn {
                    g: format!("foundation::mem::{name}"),
                },
                types,
                indices: indices.iter().map(|x| self.id(x)).collect(),
                evidence: vec![],
            },
            args: vec![],
            largs: (0..needs)
                .map(|_| c::LArg::Term { t: self.hole() })
                .collect(),
            binds: (0..gives).map(|_| self.fresh("image")).collect(),
            apart: vec![],
        };
        self.push(Frame::Assign {
            value: self.at,
            p: c::Place::Loc { x: u.clone() },
            r,
        });
        self.end(&u)
    }

    pub(super) fn present(
        &mut self,
        callee: &t::Callee,
        needs: &[t::Entry],
        f: &mut c::Target,
        args: &[c::Arg],
        largs: &mut Vec<c::LArg>,
        binds: &mut Vec<String>,
    ) -> R<()> {
        let c::Callee::Fn { g } = &f.callee else {
            return Ok(());
        };
        let Some((owner, method)) = g.rsplit_once("::") else {
            return Ok(());
        };
        if !owner
            .strip_prefix("foundation::mem::impl#")
            .is_some_and(|id| !id.contains("::"))
            || !needs.iter().all(|q| matches!(q, t::Entry::Hole))
        {
            return Ok(());
        }
        let (op, count) = match method {
            "coerce" => ("foundation::mem::coerce_with", 4),
            "coerce_ref" => ("foundation::mem::coerce_ref_with", 5),
            _ => return Ok(()),
        };
        let [src, dst] = callee.types[..] else {
            return Ok(());
        };
        let [a, b] = &f.types[..] else { return Ok(()) };
        if a == b || !f.indices.is_empty() || !f.evidence.is_empty() || binds.len() != 1 {
            return Ok(());
        }
        let p = match args {
            [
                c::Arg::Val {
                    o: c::Operand::Move { p } | c::Operand::Copy { p },
                },
            ]
            | [c::Arg::Shr { p }] => p,
            _ => return Ok(()),
        };
        let Some(pair) = self.presentations(a, b, &mut 128, Some((src, dst))) else {
            return Ok(());
        };
        if pair.left.scalar || pair.right.scalar || pair.left.wrapper || pair.right.wrapper {
            return Ok(());
        }
        // Direct transparent children are covered by the existing
        // canonical relation. Keep its postcondition for those calls.
        if pair.children.iter().flatten().all(|p| {
            (p.left.wrapper || p.left.scalar)
                && (p.right.wrapper || p.right.scalar)
                && p.children.iter().all(Option::is_none)
        }) && !matches!(a,c::Ty::Named{indices,..} if !indices.is_empty())
            && !matches!(b,c::Ty::Named{indices,..} if !indices.is_empty())
        {
            return Ok(());
        }
        if structural_contract(self.tys.d, src, dst) {
            return Ok(());
        }
        let Some(x) = self.place_snapshot(p) else {
            return Ok(());
        };
        let x = self.capture_now(&x, self.at)?;
        pair.images(self, &x, a, b)?;
        f.callee = c::Callee::Fn { g: op.into() };
        f.indices = vec![self.id(&pair.map(false)), self.id(&pair.map(true))];
        *largs = (0..count)
            .map(|_| c::LArg::Term { t: self.hole() })
            .collect();
        binds.push(self.fresh("given"));
        Ok(())
    }
}
