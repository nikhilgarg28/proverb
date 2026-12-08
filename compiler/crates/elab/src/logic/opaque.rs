use super::*;
use proverb_resolve::ItemId;

pub(crate) enum OpaqueType {
    Ready(Definition),
    Location(LocationRepresentation),
}

/// Construct the representation only after the carrier's Core model is
/// available. The source type must also supply a checked Resource witness.
pub(crate) struct LocationRepresentation {
    pub name: String,
    pub declaration: ItemId,
    pub location: ItemId,
    pub carrier: proverb_types::Ty,
    pub source_type: u32,
}

impl LocationRepresentation {
    /// An imported API may name the opaque carrier without any representation
    /// operations. It only needs an abstract type in that compilation.
    pub(crate) fn abstract_type(&self) -> Definition {
        Definition {
            name: self.name.clone(),
            r#type: Term::Sort { level: 1 },
            value: cu("PUnit", vec![1]),
            opaque_body: true,
        }
    }

    pub(crate) fn definitions(
        &self,
        resolved: &Resolved,
        checked: &Checked,
        names: &Names,
        program: &proverb_core::Program,
    ) -> Result<Vec<Definition>> {
        let adt = &checked.sigs.adts[&self.declaration];
        let at = resolved
            .world
            .file(adt.file)
            .parsed
            .tree
            .node(self.source_type);
        let location = names
            .logical_types
            .get(&self.location)
            .ok_or_else(|| unsupported(at, "this resource location's type family"))?;
        let types = crate::lower::Types {
            sigs: &checked.sigs,
            names,
            never_type_used: &names.never_type_used,
            local: None,
            parameters: &[],
        };
        let carrier = types
            .core_ty(self.carrier)
            .ok_or_else(|| unsupported(at, "this resource location's carrier"))?;
        let carrier =
            proverb_core::runtime_model::model_type(Some(program), &Default::default(), &carrier)
                .map_err(|_| unsupported(at, "this resource location's carrier model"))?;
        // A carrier model can be large. Name the field type once so the
        // sealed telescope and its projections share the same checked term.
        let representation = Definition {
            name: format!("{} field type", self.name),
            r#type: Term::Sort { level: 1 },
            value: app(c(location), carrier),
            opaque_body: false,
        };
        let nominal = Definition {
            name: self.name.clone(),
            r#type: Term::Sort { level: 1 },
            value: c(&representation.name),
            opaque_body: true,
        };
        let mut definitions = vec![representation];
        definitions.extend(opaque_definitions(nominal));
        Ok(definitions)
    }

    pub(super) fn check_source(&self, cx: &mut Context<'_>) -> Result<()> {
        let node = cx
            .resolved
            .world
            .file(cx.file)
            .parsed
            .tree
            .node(self.source_type);
        cx.ty(node)?;
        Ok(())
    }
}

fn pack(name: &str) -> String {
    format!("{name} pack")
}

fn project(name: &str) -> String {
    format!("{name} project")
}

fn round_trip(name: &str) -> String {
    format!("{name} round trip")
}

/// Check both operations against one private representation before sealing it.
/// The round-trip proof preserves the exact underlying value without revealing
/// the representation by definitional equality.
pub(crate) fn opaque_definitions(declaration: Definition) -> Vec<Definition> {
    if declaration.r#type != (Term::Sort { level: 1 }) {
        // Loc<R> has its own checked resource interface and no source
        // operations for turning its private representation into a location.
        return vec![declaration];
    }
    let name = &declaration.name;
    let nominal = c(name);
    let representation = declaration.value.clone();
    let value = Term::Bound { index: 0 };
    let constructor = Definition {
        name: pack(name),
        r#type: pi(representation.clone(), nominal.clone()),
        value: lam(representation.clone(), value.clone()),
        opaque_body: false,
    };
    let projection = Definition {
        name: project(name),
        r#type: pi(nominal.clone(), representation.clone()),
        value: lam(nominal, value.clone()),
        opaque_body: false,
    };
    let round_trip = Definition {
        name: round_trip(name),
        r#type: pi(
            representation.clone(),
            apps(
                cu("Eq", vec![1]),
                [
                    representation.clone(),
                    app(
                        c(&projection.name),
                        app(c(&constructor.name), value.clone()),
                    ),
                    value.clone(),
                ],
            ),
        ),
        value: lam(
            representation.clone(),
            apps(cu("Eq.refl", vec![1]), [representation, value]),
        ),
        opaque_body: false,
    };
    proverb_core::proof_kernel::seal::definitions(
        format!("{name} representation"),
        &[
            (declaration, 2),
            (constructor, 1),
            (projection, 1),
            (round_trip, 0),
        ],
    )
}

impl Context<'_> {
    pub(super) fn opaque_struct(&self, receiver: &Receiver) -> Option<&str> {
        let Receiver::Item(id) = receiver else {
            return None;
        };
        let adt = self.checked.sigs.adts.get(id)?;
        if !adt.generics.is_empty() || self.names.abstract_logical_types.contains(id) {
            return None;
        }
        self.names.logical_types.get(id).map(String::as_str)
    }

    pub(super) fn opaque_constructor(&mut self, expression: Node<'_>) -> Result<Term> {
        let path = expression
            .child(K::PathExpr)
            .ok_or_else(|| unsupported(expression, "this logical struct constructor"))?;
        let receiver = self.traits.receiver(self, path)?;
        let Receiver::Item(id) = receiver else {
            return Err(unsupported(path, "this logical struct constructor"));
        };
        let adt = self
            .checked
            .sigs
            .adts
            .get(&id)
            .filter(|_| self.names.logical_types.contains_key(&id))
            .ok_or_else(|| unsupported(path, "this logical struct constructor"))?;
        let [field] = adt.fields.as_slice() else {
            return Err(unsupported(path, "this logical struct constructor"));
        };
        let mut initializers = expression.children().filter(|n| n.kind() == K::FieldInit);
        let label = initializers
            .next()
            .and_then(|n| n.child(K::Ident).map(|label| (n, label)));
        let Some((init, label)) = label.filter(|(_, label)| {
            initializers.next().is_none() && label.text(self.text) == field.name
        }) else {
            return Err(Box::new(Diagnostic::new(
                proverb_types::codes::MISMATCH,
                format!(
                    "this constructor requires exactly one `{}` field",
                    field.name
                ),
                expression.span(),
                "supply the declared field",
            )));
        };
        self.visible_model_field(adt, field.vis, label)?;
        let name = self
            .opaque_struct(&receiver)
            .ok_or_else(|| unsupported(path, "this logical struct constructor"))?;
        let constructor = c(&pack(name));
        let Term::Pi { domain, .. } = self.infer(constructor.clone(), path)? else {
            return Err(self.mismatch(path));
        };
        let value = children(init).into_iter().next().unwrap_or(label);
        Ok(app(constructor, self.logical_value(value, &domain, value)?))
    }

    pub(super) fn opaque_projector(&self, receiver: &Receiver) -> Option<Term> {
        Some(c(&project(self.opaque_struct(receiver)?)))
    }

    pub(super) fn opaque_field_equation(&self, value: &Term) -> Option<Term> {
        let Term::App { r#fn, arg } = value else {
            return None;
        };
        let Term::Constant { name, .. } = r#fn.as_ref() else {
            return None;
        };
        let name = name.strip_suffix(" project")?;
        let Term::App { r#fn, arg } = arg.as_ref() else {
            return None;
        };
        if !matches!(r#fn.as_ref(), Term::Constant { name: constructor, .. } if *constructor == pack(name))
        {
            return None;
        }
        let (&id, _) = self
            .names
            .logical_types
            .iter()
            .find(|(_, key)| *key == name)?;
        let adt = &self.checked.sigs.adts[&id];
        let [field] = adt.fields.as_slice() else {
            return None;
        };
        let world = &self.resolved.world;
        if !world.visibility_permits(field.vis, adt.file, self.file) {
            return None;
        }
        Some(app(c(&round_trip(name)), (**arg).clone()))
    }
}
