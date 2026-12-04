//! Construction of structural enum models, using resolved declaration identity.
use super::*;
use proverb_core::runtime_model as model;

impl Context<'_> {
    pub(super) fn variant_receiver(&self, path: Node<'_>) -> Option<(Receiver, usize)> {
        let segments = path
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .collect::<Vec<_>>();
        let token = segments.last()?.child(K::Ident)?;
        let Def::Variant(owner, variant) = resolved_at(self.resolved, self.file, token.index())?
        else {
            return None;
        };
        let receiver = if let Some(segment) = segments.iter().rev().nth(1) {
            let name = segment.child(K::Ident)?;
            self.traits.receiver_segment(self, *segment, name).ok()?
        } else {
            Receiver::Item(owner)
        };
        match &receiver {
            Receiver::Item(id) | Receiver::Applied(id, _) if *id == owner => {
                Some((receiver, variant as usize))
            }
            _ => None,
        }
    }

    pub(super) fn logical_variant(
        &mut self,
        path: Node<'_>,
        args: &[Node<'_>],
    ) -> Result<Option<Term>> {
        let Some((receiver, variant)) = self.variant_receiver(path) else {
            return Ok(None);
        };
        if path
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()
            .is_some_and(|n| n.child(K::GenericArgs).is_some())
        {
            return Err(unsupported(
                path,
                "type arguments on a logical variant rather than its enum",
            ));
        }
        if path.child(K::ValueArgs).is_some()
            || path
                .children()
                .any(|n| n.kind() == K::PathSeg && n.child(K::ValueArgs).is_some())
        {
            return Err(unsupported(path, "an indexed logical enum constructor"));
        }
        let id = match &receiver {
            Receiver::Item(id) | Receiver::Applied(id, _) => *id,
            _ => unreachable!(),
        };
        // Resolution uses Variant for both enum variants and proposition proof
        // constructors. Only the former currently have structural model data.
        let declaration = self
            .checked
            .sigs
            .adts
            .get(&id)
            .ok_or_else(|| unsupported(path, "construction of a declared proposition proof"))?;
        self.model_requirements(&receiver, path)?;
        let available = self
            .runtime_models
            .iter()
            .map(|(r, position)| {
                (
                    r.clone(),
                    Term::Bound {
                        index: (self.parameters.len() - 1 - position) as u32,
                    },
                )
            })
            .collect::<Vec<_>>();
        let (shape, variants) = self
            .traits
            .enum_model(&receiver, &available)
            .ok_or_else(|| unsupported(path, "this logical enum constructor's model"))?;
        let fields = &variants[variant];
        if fields.len() != args.len() {
            return Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::WRONG_COUNT,
                    format!(
                        "`{}` expects {} payload values, but {} were supplied",
                        declaration.variants[variant].name,
                        fields.len(),
                        args.len()
                    ),
                    path.span(),
                    "payload count does not match the variant",
                )
                .help("supply one logical value for each payload field"),
            ));
        }
        let values = args
            .iter()
            .zip(fields)
            .map(|(arg, ty)| self.logical_value(*arg, ty, *arg))
            .collect::<Result<Vec<_>>>()?;
        let payload = model::enum_payload_value(&variants, variant, &values)
            .map_err(|_| unsupported(path, "this logical enum constructor"))?;
        let (tail, marker) = model::marker(&shape.origin)
            .map_err(|_| unsupported(path, "this logical enum identity"))?;
        let value = model::product_value(
            &[model::enum_payload_type(&variants)
                .map_err(|_| unsupported(path, "this logical enum model"))?],
            tail,
            &[payload],
            marker,
        )
        .map_err(|_| unsupported(path, "this logical enum constructor"))?;
        let expected = self
            .model(&receiver)
            .ok_or_else(|| unsupported(path, "this logical enum model"))?;
        if !self.check(value.clone(), expected) {
            return Err(self.mismatch(path));
        }
        Ok(Some(value))
    }
}
