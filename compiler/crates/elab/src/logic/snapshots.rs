//! Snapshot annotations and checked reads of scalar places.
use super::*;

fn unsigned_snapshot_family(max: Term) -> Term {
    lam(c("Nat"), apps(c("Nat.le"), [Term::Bound { index: 0 }, max]))
}

impl Context<'_> {
    fn snapshot_place_receiver(&self, place: Node<'_>) -> Result<Receiver> {
        if capture_form(self.resolved, self.file, place) == Some("final") {
            return self.snapshot_place_receiver(final_operand(place)?);
        }
        match place.kind() {
            K::ParenExpr => return self.snapshot_place_receiver(one(place)?),
            K::FieldExpr => {
                let base = one(place)?;
                let receiver = self.snapshot_place_receiver(base)?;
                let name = place
                    .children()
                    .skip_while(|n| n.kind() != K::Dot)
                    .find(|n| n.kind() == K::Ident)
                    .ok_or_else(|| unsupported(place, "this snapshot field"))?;
                return self
                    .field_receiver(&receiver, name.text(self.text))
                    .ok_or_else(|| unsupported(place, "this snapshot field's source type"));
            }
            K::PathExpr => {}
            _ => {
                return Err(unsupported(
                    place,
                    "a snapshot outside a binding or field place",
                ));
            }
        }
        let mut segments = place.children().filter(|n| n.kind() == K::PathSeg);
        let segment = segments
            .next()
            .ok_or_else(|| unsupported(place, "this snapshot place"))?;
        if segments.next().is_some()
            || place.child(K::ValueArgs).is_some()
            || segment.child(K::GenericArgs).is_some()
            || segment.child(K::ValueArgs).is_some()
        {
            return Err(unsupported(place, "a snapshot outside a plain binding"));
        }
        let name = segment
            .children()
            .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))
            .and_then(|name| resolved_at(self.resolved, self.file, name.index()));
        let Some(Def::Local(local)) = name else {
            return Err(unsupported(place, "a snapshot without a local place"));
        };
        let scope = self
            .scope()
            .ok_or_else(|| unsupported(place, "a snapshot outside a function"))?;
        // Use the source declaration, even when a different type's model
        // happens to have the same logical representation.
        let receiver = if local.kind == proverb_resolve::LocalKind::Result {
            Receiver::from_type(self.checked, scope.ret, &scope.generics)
        } else if let Some(param) = scope.params.iter().find(|p| p.decl == local.decl) {
            Receiver::from_type(self.checked, param.ty, &scope.generics)
        } else {
            self.runtime_receiver(place)
        };
        receiver.ok_or_else(|| unsupported(place, "a snapshot of this place type"))
    }
    pub(super) fn snapshot_read(&mut self, at: Node<'_>) -> Result<Term> {
        let place = one(at)?;
        let Receiver::Builtin(i) = self.snapshot_place_receiver(place)? else {
            return Err(unsupported(place, "a snapshot of this place type"));
        };
        let value = self.expr(place)?;
        let name = proverb_resolve::names::BUILTIN[i as usize].0;
        if name == "bool" {
            return Ok(value);
        }
        let integer = proverb_types::IntTy::from_name(name)
            .filter(|t| !t.signed())
            .ok_or_else(|| unsupported(place, "a snapshot capture of this scalar type"))?;
        let max = Term::Nat {
            value: integer.max(self.checked.sigs.target).to_string(),
        };
        let bound = apps(c("Nat.le"), [value.clone(), max.clone()]);
        let proof = self.proof(&bound).ok_or_else(|| {
            unsupported(
                place,
                "an unsigned snapshot without range evidence for the current value",
            )
        })?;
        Ok(apps(
            cu("PSigma.mk", vec![1, 0]),
            [c("Nat"), unsigned_snapshot_family(max), value, proof],
        ))
    }

    /// Translate a snapshot annotation without going through the source type's
    /// replaceable Model implementation.
    pub(super) fn snapshot_type(&mut self, path: Node<'_>, segment: Node<'_>) -> Result<Term> {
        if path.child(K::ValueArgs).is_some()
            || path.children().any(|part| {
                part.child(K::ValueArgs).is_some()
                    || part.index() != segment.index() && part.child(K::GenericArgs).is_some()
            })
        {
            return Err(unsupported(
                path,
                "indices or qualifier arguments on a snapshot type",
            ));
        }
        let arguments = segment
            .child(K::GenericArgs)
            .map(children)
            .unwrap_or_default();
        let [arg] = arguments.as_slice() else {
            return Err(unsupported(path, "a snapshot without one type argument"));
        };
        if arg.kind() == K::ProofType {
            let proposition = self.ty(*arg)?;
            if !self.check(proposition.clone(), Term::Sort { level: 0 }) {
                return Err(self.mismatch(*arg));
            }
            return Ok(proposition);
        }
        let arg_segment = arg.children().filter(|n| n.kind() == K::PathSeg).last();
        let def = arg_segment
            .and_then(|seg| seg.child(K::Ident))
            .and_then(|name| resolved_at(self.resolved, self.file, name.index()));
        match def {
            Some(Def::Builtin(i)) => {
                let name = proverb_resolve::names::BUILTIN[i as usize].0;
                if name == "Snap" {
                    return self.ty(*arg);
                }
                if arg.child(K::ValueArgs).is_none()
                    && !arg.children().any(|part| {
                        part.child(K::GenericArgs).is_some() || part.child(K::ValueArgs).is_some()
                    })
                {
                    if matches!(name, "bool" | "Int" | "Nat" | "Prop") {
                        return self.builtin(*arg, name);
                    }
                    if let Some(integer) =
                        proverb_types::IntTy::from_name(name).filter(|t| !t.signed())
                    {
                        let max = integer.max(self.checked.sigs.target);
                        return Ok(apps(
                            cu("PSigma", vec![1, 0]),
                            [
                                c("Nat"),
                                unsigned_snapshot_family(Term::Nat {
                                    value: max.to_string(),
                                }),
                            ],
                        ));
                    }
                }
            }
            Some(Def::Local(local))
                if self.scope().is_some_and(|scope| {
                    scope.generics.iter().any(|p| {
                        p.decl == local.decl
                            && p.copy
                            && logical_carrier(self.resolved, scope.file, p)
                    })
                }) =>
            {
                return self.ty(*arg);
            }
            _ => {}
        }
        Err(unsupported(*arg, "the structural snapshot of this type"))
    }
}
