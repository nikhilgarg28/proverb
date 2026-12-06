//! Dispatch once, then test candidate guards in source order for the captured tag.
//! By-value matches bind each payload once. A tag-only borrowed match inspects the place.
use super::*;
use match_arms::Candidate;

mod guarded_place;
pub(super) use guarded_place::GuardRestore;
mod sibling_tags;
use proverb_resolve::ItemId;

#[derive(Clone, Default)]
struct VariantPath<'a> {
    binds: Vec<String>,
    candidates: Vec<Candidate<'a>>,
    keeps_whole_field: bool,
    retains_subject: bool,
    selected_arm: Option<Place>,
    inner: Option<Box<TagBranches<'a>>>,
    sibling: Option<(String, Discriminant, Vec<VariantPath<'a>>)>,
}

#[derive(Clone)]
struct TagBranches<'a> {
    field: usize,
    move_contents: bool,
    owner: Discriminant,
    paths: Vec<VariantPath<'a>>,
    names: Vec<(String, u32)>,
}

impl<'a> VariantPath<'a> {
    fn open(&self) -> bool {
        match &self.inner {
            Some(inner) => inner.paths.iter().any(Self::open),
            None => self.candidates.last().is_none_or(|arm| arm.guard.is_some()),
        }
    }

    /// Split on the captured field once. Earlier guards are candidates for
    /// every tag, including tags introduced by later source arms.
    fn split(&mut self, field: usize, owner: Discriminant, count: usize, at: Span) -> R<()> {
        if let Some(inner) = &self.inner {
            if (inner.field, inner.owner) != (field, owner) {
                return Err(ny(
                    at,
                    "here",
                    "nested constructor tests on different payload fields",
                ));
            }
        } else {
            let prefix = VariantPath {
                keeps_whole_field: !self.candidates.is_empty(),
                candidates: std::mem::take(&mut self.candidates),
                ..Default::default()
            };
            self.inner = Some(Box::new(TagBranches {
                field,
                move_contents: false,
                owner,
                paths: vec![prefix; count],
                names: vec![],
            }));
        }
        Ok(())
    }

    fn push(&mut self, tag: Option<usize>, candidate: Candidate<'a>) -> bool {
        if let Some(inner) = &mut self.inner {
            let paths = match tag {
                Some(i) => std::slice::from_mut(&mut inner.paths[i]),
                None => inner.paths.as_mut_slice(),
            };
            let mut reached = false;
            for path in paths {
                if path.open() {
                    path.keeps_whole_field |= tag.is_none();
                    path.candidates.push(candidate);
                    reached = true;
                }
            }
            reached
        } else {
            self.candidates.push(candidate);
            true
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Discriminant {
    Enum(ItemId),
    Bool,
}

impl Discriminant {
    fn count(self, sigs: &Sigs) -> usize {
        match self {
            Self::Enum(id) => sigs.adts[&id].variants.len(),
            Self::Bool => 2,
        }
    }

    fn tag(self, sigs: &Sigs, index: usize) -> &str {
        match self {
            Self::Enum(id) => &sigs.adts[&id].variants[index].name,
            Self::Bool => ["true", "false"][index],
        }
    }
}

struct EnumDispatch<'a> {
    subject: Subject,
    owner: Discriminant,
    paths: Vec<VariantPath<'a>>,
    names: Option<PatternNames>,
}

fn arm_pattern(arm: Node<'_>) -> Option<Node<'_>> {
    arm.children()
        .find(|n| !n.is_token() && !is_expr_kind(n.kind()))
}

pub(super) enum Subject {
    Value(Operand),
    Borrow(Mode, Place),
    /// Shared projections made solely to capture nested tags. Release them
    /// before evaluating a guard or body that may consume the original place.
    InspectTags {
        place: Place,
        holds: Vec<String>,
    },
    /// Only source places need the additional source alias and ownership checks.
    MoveBound(Place, Option<(Ty, Span)>),
}

fn tag_pattern(pat: Node<'_>) -> bool {
    matches!(
        pat.kind(),
        K::WildPat | K::IdentPat | K::PathPat | K::TupleStructPat
    ) && pat
        .children()
        .filter(|n| !n.is_token())
        .all(|n| n.kind() == K::WildPat)
}

/// Each binding arm of a value match moves the subject separately. An arm's
/// proof name refers to the captured model and never moves the value.
pub(super) fn tag_arm(arm: Node<'_>) -> bool {
    arm_pattern(arm).is_some_and(tag_pattern)
}

impl<'a> Lw<'a> {
    fn pattern_test(&self, pattern: Node<'_>) -> Option<(Discriminant, usize)> {
        if pattern.kind() == K::LitPat {
            if pattern.child(K::True).is_some() {
                return Some((Discriminant::Bool, 0));
            }
            if pattern.child(K::False).is_some() {
                return Some((Discriminant::Bool, 1));
            }
        }
        self.payload_tag(pattern)
            .map(|(owner, index)| (Discriminant::Enum(owner), index))
    }

    fn payload_tag(&self, pattern: Node<'_>) -> Option<(ItemId, usize)> {
        if !matches!(pattern.kind(), K::IdentPat | K::PathPat | K::TupleStructPat) {
            return None;
        }
        let token = pattern
            .children()
            .take_while(|n| n.kind() != K::LParen)
            .filter(|n| n.kind() == K::Ident)
            .last()?;
        match self.def(token)? {
            Def::Variant(owner, index)
                if self.checked.sigs.adts.get(&owner)?.kind == proverb_types::AdtKind::Enum =>
            {
                Some((owner, index as usize))
            }
            _ => None,
        }
    }

    pub(super) fn payload_projection(&mut self, expr: Node<'a>) -> R<Stmt> {
        let unsupported = || ny(expr.span(), "here", "this enum payload accessor");
        let borrow = first_expr(expr).ok_or_else(unsupported)?;
        let exclusive = self.checked.sigs.fns[self.current.0 as usize].ret_mode == Mode::Mut;
        if borrow.kind() != K::RefExpr || borrow.child(K::Mut).is_some() != exclusive {
            return Err(unsupported());
        }
        let subject = first_expr(borrow).ok_or_else(unsupported)?;
        if subject.kind() != K::PathExpr {
            return Err(unsupported());
        }
        let parent = self.place(subject)?;
        let parents = if exclusive {
            &self.borrowed
        } else {
            &self.shared
        };
        if !matches!(&parent, Place::Loc(name) if parents.contains(name)) {
            return Err(unsupported());
        }
        let Kind::Adt(owner, _) = self.tys.kind(self.ty_of(subject)?) else {
            return Err(unsupported());
        };
        let mut arms = Vec::new();
        for arm in expr.children().filter(|n| n.kind() == K::MatchArm) {
            if arm.child(K::If).is_some() || arm.child(K::Ident).is_some() {
                return Err(unsupported());
            }
            let pattern = arm_pattern(arm).ok_or_else(unsupported)?;
            let (item, tag) = self.payload_tag(pattern).ok_or_else(unsupported)?;
            let mut body = first_expr(arm).ok_or_else(unsupported)?;
            if body.kind() == K::RefExpr && body.child(K::Mut).is_some() == exclusive {
                body = first_expr(body).ok_or_else(unsupported)?;
            }
            if item != owner {
                return Err(unsupported());
            }
            let variant = &self.checked.sigs.adts[&owner].variants[tag];
            let name = variant.name.clone();
            let slots = self.payload_slots(variant.payload.len());
            let mut returned = None;
            let fields = || pattern.children().filter(|p| !p.is_token());
            if fields().count() != slots.len() || arms.iter().any(|a: &Arm| a.variant == name) {
                return Err(unsupported());
            }
            if body.kind() == K::CallExpr
                && matches!(self.tys.kind(self.ty_of(body)?), Kind::Never)
                && fields().all(|field| field.kind() == K::WildPat)
            {
                self.open();
                self.effect(body)?;
                arms.push(Arm {
                    variant: name,
                    binds: vec![],
                    body: self.close(true),
                });
                continue;
            }
            if exclusive && slots.is_empty() && body.kind() == K::Block {
                arms.push(Arm {
                    variant: name,
                    binds: vec![],
                    body: self.projection_body(body, body.span())?,
                });
                continue;
            }
            let block = exclusive && body.kind() == K::Block;
            if block {
                let mut statements = body
                    .children()
                    .filter(|n| !n.is_token())
                    .collect::<Vec<_>>();
                let tail = statements.pop().ok_or_else(unsupported)?;
                if tail.kind() != K::ExprStmt || tail.child(K::Semi).is_some() {
                    return Err(unsupported());
                }
                self.open();
                for stmt in statements {
                    if !self.statement(stmt)? {
                        return Err(unsupported());
                    }
                }
                body = first_expr(tail).ok_or_else(unsupported)?;
            }
            if body.kind() != K::PathExpr {
                return Err(unsupported());
            }
            let selected = self.local_of(body).ok_or_else(unsupported)?;
            for (field, slot) in fields().zip(&slots) {
                if field.kind() == K::WildPat {
                    continue;
                }
                let binding = crate::pattern_binding(self.resolved, self.file, field)
                    .ok_or_else(unsupported)?;
                if binding.index() == selected {
                    returned = Some(slot.clone());
                }
            }
            let yield_place =
                Stmt::ReturnPlace(Place::Loc(returned.ok_or_else(unsupported)?), vec![]);
            let body = if block {
                self.emit(yield_place);
                self.close(true)
            } else {
                yield_place
            };
            arms.push(Arm {
                variant: name,
                binds: slots,
                body,
            });
        }
        let access = if exclusive {
            proverb_core::CaseAccess::Borrow(proverb_core::Mode::Mut)
        } else {
            proverb_core::CaseAccess::ShareBound
        };
        let case = |arms| Stmt::CasePlace(access, parent, arms);
        if !self.typed_proofs {
            return Ok(case(arms));
        }
        self.blocks.push(Vec::new());
        self.emit_enum_match(expr, case, arms, None, false)?;
        Ok(Stmt::Block(
            self.blocks.pop().expect("accessor match block"),
        ))
    }

    fn payload_slots(&mut self, count: usize) -> Vec<String> {
        (0..count)
            .map(|_| {
                let bind = format!("$match payload {}", self.next);
                self.next += 1;
                self.taken.insert(bind.clone());
                bind
            })
            .collect()
    }

    /// A tag-only case borrows its captured field. Once an arm needs the
    /// contents, a value case on a copy keeps the whole field for fallback arms.
    fn nested_bindings(
        &mut self,
        inner: &mut TagBranches<'a>,
        tag: usize,
        pat: Node<'_>,
        guard: Option<Node<'_>>,
        field_ty: Ty,
        arguments: proverb_types::List,
    ) -> R<()> {
        let Discriminant::Enum(owner) = inner.owner else {
            return Ok(());
        };
        let variant = &self.checked.sigs.adts[&owner].variants[tag];
        let fields = || pat.children().filter(|p| !p.is_token());
        if fields().count() != variant.payload.len() {
            return Err(ny(
                pat.span(),
                "here",
                "this nested variant payload pattern",
            ));
        }
        if fields().all(|p| p.kind() == K::WildPat) {
            return Ok(());
        }
        let args = self.tys.list(arguments);
        if !self.tys.copy_with(field_ty, &|i| {
            args.get(i as usize).is_some_and(|&ty| self.tys.copy(ty))
        }) {
            inner.move_contents = true;
        }
        let slots = &mut inner.paths[tag].binds;
        if slots.is_empty() {
            *slots = self.payload_slots(variant.payload.len());
        }
        for (field, slot) in fields().zip(slots) {
            match field.kind() {
                K::WildPat => {}
                K::IdentPat => self.name_match_binding(field, slot, guard)?,
                _ => return Err(ny(field.span(), "here", "this nested payload pattern")),
            }
        }
        Ok(())
    }

    pub(super) fn binds_value(&self, pat: Node<'_>) -> bool {
        crate::pattern_binding(self.resolved, self.file, pat).is_some()
            || pat
                .children()
                .filter(|p| !p.is_token())
                .any(|p| self.binds_value(p))
    }

    pub(super) fn nonbinding_arm(&self, arm: Node<'_>) -> bool {
        arm_pattern(arm).is_some_and(|pattern| !self.binds_value(pattern))
    }

    pub(super) fn nested_tag_arm(&self, arm: Node<'_>) -> bool {
        arm_pattern(arm)
            .is_some_and(|p| p.children().any(|field| self.pattern_test(field).is_some()))
    }

    pub(super) fn ordered_enum_match(
        &mut self,
        expr: Node<'a>,
        subject: Subject,
        (id, arguments): (ItemId, proverb_types::List),
        dst: Option<Place>,
        returning: bool,
    ) -> R<()> {
        if let Some(paths) = self.sibling_tag_paths(expr, id, &subject)? {
            self.settle();
            self.emit_dispatch(
                expr,
                EnumDispatch {
                    subject,
                    owner: Discriminant::Enum(id),
                    paths,
                    names: None,
                },
                dst,
                returning,
            )?;
            return Ok(());
        }
        let arms = expr.children().filter(|c| c.kind() == K::MatchArm);
        let dispatch = self.plan_enum_arms(expr, subject, id, arguments, arms)?;
        self.settle();
        self.emit_dispatch(expr, dispatch, dst, returning)?;
        Ok(())
    }

    fn plan_enum_arms(
        &mut self,
        expr: Node<'a>,
        subject: Subject,
        id: ItemId,
        arguments: proverb_types::List,
        arms: impl Iterator<Item = Node<'a>>,
    ) -> R<EnumDispatch<'a>> {
        let adt = &self.checked.sigs.adts[&id];
        let borrowed = matches!(subject, Subject::Borrow(..) | Subject::InspectTags { .. });
        let mut paths = vec![VariantPath::default(); adt.variants.len()];
        let mut names_by_variant = Vec::new();
        for arm in arms {
            let pattern =
                arm_pattern(arm).ok_or_else(|| ny(arm.span(), "here", "this enum pattern"))?;
            let args = exprs(arm);
            let (guard, body) = match args.as_slice() {
                [body] => (None, *body),
                [guard, body] => (Some(*guard), *body),
                _ => return Err(ny(arm.span(), "here", "this enum arm")),
            };
            let selected = if pattern.kind() == K::WildPat {
                None
            } else {
                let tag = pattern
                    .children()
                    .take_while(|c| c.kind() != K::LParen)
                    .filter(|c| c.kind() == K::Ident)
                    .last();
                let Some(Def::Variant(owner, index)) = tag.and_then(|t| self.def(t)) else {
                    return Err(ny(
                        pattern.span(),
                        "here",
                        "a guarded arm with this pattern",
                    ));
                };
                if owner != id {
                    return Err(ny(pattern.span(), "here", "a variant of another enum"));
                }
                Some(index as usize)
            };
            let retains_subject =
                matches!(subject, Subject::MoveBound(_, Some(_))) && !self.binds_value(pattern);
            let mut reached = false;
            let indices = selected.map_or(0..paths.len(), |index| index..index + 1);
            'variant: for idx in indices {
                let path = &mut paths[idx];
                if !path.open() {
                    continue;
                }
                let mut inner_tag = None;
                let variant = &adt.variants[idx];
                let extract = match subject {
                    Subject::Value(_) => true,
                    Subject::Borrow(..) | Subject::InspectTags { .. } => !tag_pattern(pattern),
                    Subject::MoveBound(..) => !tag_pattern(pattern),
                };
                if extract && path.binds.is_empty() {
                    path.binds = self.payload_slots(variant.payload.len());
                }
                if selected.is_some() {
                    let fields = pattern
                        .children()
                        .filter(|p| !p.is_token())
                        .collect::<Vec<_>>();
                    if fields.len() != variant.payload.len() {
                        return Err(ny(pattern.span(), "here", "this variant payload pattern"));
                    }
                    if matches!(subject, Subject::Borrow(Mode::Mut, _))
                        && fields.iter().any(|p| {
                            !matches!(p.kind(), K::WildPat | K::IdentPat)
                                && self.pattern_test(*p).is_none()
                        })
                    {
                        return Err(ny(
                            pattern.span(),
                            "here",
                            "a borrowed enum payload alias or nested pattern",
                        ));
                    }
                    for (field, pat) in fields.into_iter().enumerate() {
                        if let Some((owner, index)) = self.pattern_test(pat) {
                            let count = owner.count(&self.checked.sigs);
                            path.split(field, owner, count, pat.span())?;
                            let inner = path.inner.as_mut().expect("nested tag split");
                            if !inner.paths[index].open() {
                                continue 'variant;
                            }
                            self.nested_bindings(
                                inner,
                                index,
                                pat,
                                if borrowed { None } else { guard },
                                variant.payload[field],
                                arguments,
                            )?;
                            inner_tag = Some(index);
                            continue;
                        }

                        match pat.kind() {
                            K::WildPat => {}
                            K::IdentPat => self.name_match_binding(
                                pat,
                                &path.binds[field],
                                if borrowed { None } else { guard },
                            )?,
                            _ => {
                                return Err(ny(
                                    pat.span(),
                                    "here",
                                    "a nested guarded enum pattern",
                                ));
                            }
                        }
                    }
                }
                let mut candidate = Candidate::new(guard, body);
                if matches!(subject, Subject::Borrow(Mode::Mut, _)) && selected.is_some() {
                    candidate.payload_pattern = Some(pattern);
                }
                if !path.push(inner_tag, candidate) {
                    continue;
                }
                path.retains_subject |= retains_subject;
                reached = true;
                if let Some(name) = arm.child(K::Ident) {
                    if selected.is_none() {
                        return Err(ny(
                            pattern.span(),
                            "here",
                            "a named proof on a wildcard enum pattern",
                        ));
                    }
                    if let Some(tag) = inner_tag {
                        let inner = path.inner.as_mut().expect("nested tag split");
                        let tag_name = inner.owner.tag(&self.checked.sigs, tag).to_owned();
                        inner.names.push((tag_name, name.index()));
                    } else {
                        names_by_variant.push((variant.name.clone(), name.index()));
                    }
                }
            }
            if !reached {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
            }
        }
        if paths
            .iter()
            .any(|path| path.retains_subject && !path.binds.is_empty())
        {
            return Err(ny(
                expr.span(),
                "here",
                "inspecting a nested payload while another arm needs the whole non-Copy place",
            ));
        }
        Ok(EnumDispatch {
            subject,
            owner: Discriminant::Enum(id),
            paths,
            names: (!names_by_variant.is_empty()).then_some(PatternNames::Cases(names_by_variant)),
        })
    }

    /// Emit one checked Core case per discriminant, preserving the ownership
    /// and cleanup states of the source paths that actually continue.
    fn emit_dispatch(
        &mut self,
        expr: Node<'a>,
        dispatch: EnumDispatch<'a>,
        dst: Option<Place>,
        returning: bool,
    ) -> R<bool> {
        self.emit_dispatch_with_payload(expr, dispatch, dst, returning, None)
    }

    fn emit_dispatch_with_payload(
        &mut self,
        expr: Node<'a>,
        dispatch: EnumDispatch<'a>,
        dst: Option<Place>,
        returning: bool,
        ancestor_depth: Option<usize>,
    ) -> R<bool> {
        let EnumDispatch {
            subject,
            owner,
            paths,
            names,
        } = dispatch;
        let before = self.deferred.clone();
        let opened = self.opened.clone();
        let mut states = Vec::new();
        let mut opens = Vec::new();
        let mut cases = Vec::new();
        let share_fields = matches!(
            subject,
            Subject::Borrow(Mode::Shr, _) | Subject::InspectTags { .. }
        ) && paths.iter().any(|path| !path.binds.is_empty());
        for (index, path) in paths.into_iter().enumerate() {
            self.open();
            let own_depth = (matches!(subject, Subject::Borrow(Mode::Mut, _))
                && !path.binds.is_empty())
            .then_some(self.scopes.len());
            let payload_depth = ancestor_depth.or(own_depth);
            // A nested mutable decision leaves the hold chain to its arms.
            // The leaf knows whether the selected pattern binds a payload.
            let nested_cleanup = payload_depth.is_some() && path.inner.is_some();
            let arm_cleanup = payload_depth.filter(|_| {
                (ancestor_depth.is_some() || path.candidates.len() > 1)
                    && path.sibling.is_none()
                    && path.inner.is_none()
                    && path.selected_arm.is_none()
            });
            if let Subject::MoveBound(place, Some((ty, at))) = &subject
                && !path.binds.is_empty()
            {
                self.place_operand(place.clone(), *ty, *at)?;
            }
            if let Subject::Borrow(mode, parent) = &subject {
                let shown = self
                    .shown
                    .get(parent.root())
                    .cloned()
                    .or_else(|| {
                        self.alias_of(parent.root())
                            .map(|ancestor| ancestor.shown.clone())
                    })
                    .unwrap_or_else(|| self.source_name(parent.root()));
                for name in &path.binds {
                    self.aliases.push(Alias {
                        core: name.clone(),
                        place: parent.clone(),
                        mode: *mode,
                        depth: self.scopes.len(),
                        name: self.source_name(name),
                        shown: shown.clone(),
                        at: expr.span(),
                        lifetime: None,
                        temporary: false,
                        guard_binding: false,
                    });
                }
            } else if !matches!(subject, Subject::InspectTags { .. }) {
                self.scopes
                    .last_mut()
                    .expect("open")
                    .extend(path.binds.iter().cloned());
            }
            let ended = if let Some((slot, owner, paths)) = path.sibling {
                let mut holds = match &subject {
                    Subject::InspectTags { holds, .. } => holds.clone(),
                    _ => Vec::new(),
                };
                if share_fields {
                    holds.extend(path.binds.iter().cloned());
                }
                let nested = EnumDispatch {
                    subject: Subject::InspectTags {
                        place: Place::Loc(slot),
                        holds,
                    },
                    owner,
                    paths,
                    names: None,
                };
                !self.emit_dispatch(expr, nested, dst.clone(), returning)?
            } else if let Some(inner) = path.inner {
                let TagBranches {
                    field,
                    move_contents,
                    owner,
                    mut paths,
                    names,
                } = *inner;
                let slot = &path.binds[field];
                let place = Place::Loc(slot.clone());
                let subject = if let Subject::InspectTags { holds, .. } = &subject {
                    let mut holds = holds.clone();
                    holds.extend(path.binds.iter().cloned());
                    Subject::InspectTags { place, holds }
                } else if let Subject::Borrow(mode, _) = subject {
                    Subject::Borrow(mode, place)
                } else if move_contents {
                    // Candidates for this tag can inspect the same bound payload
                    // across guards. A candidate for the whole field may need the
                    // original enum on failure, so it cannot share an eager move.
                    for path in &paths {
                        if !path.binds.is_empty() && path.keeps_whole_field {
                            let guard = path.candidates.iter().find_map(|arm| arm.guard);
                            return Err(ny(
                                guard.map_or(expr.span(), |g| g.span()),
                                "here",
                                "moving a nested non-Copy enum payload across a guard",
                            ));
                        }
                    }
                    Subject::MoveBound(place, None)
                } else if let Discriminant::Enum(owner) = owner
                    && paths.iter().any(|path| !path.binds.is_empty())
                {
                    for (path, variant) in paths
                        .iter_mut()
                        .zip(&self.checked.sigs.adts[&owner].variants)
                    {
                        if path.binds.is_empty() {
                            path.binds = self.payload_slots(variant.payload.len());
                        }
                    }
                    Subject::Value(Operand::Copy(place))
                } else {
                    Subject::Borrow(Mode::Shr, place)
                };
                let dispatch = EnumDispatch {
                    subject,
                    owner,
                    paths,
                    names: (!names.is_empty()).then(|| PatternNames::NestedCases {
                        payload: slot.clone(),
                        names,
                    }),
                };
                !self.emit_dispatch_with_payload(
                    expr,
                    dispatch,
                    dst.clone(),
                    returning,
                    payload_depth,
                )?
            } else if let Some(selected) = path.selected_arm {
                let (body, ended) = self.selected_guard_body(
                    &selected,
                    &path.candidates,
                    dst.clone(),
                    returning,
                    expr.span(),
                )?;
                self.emit(body);
                ended
            } else {
                if let Subject::InspectTags { holds, .. } = &subject {
                    for name in holds.iter().rev() {
                        self.emit(Stmt::Release(name.clone()));
                    }
                }
                let (body, ended) = if let Some(depth) = arm_cleanup {
                    self.mutable_payload_candidates(
                        &path.candidates,
                        dst.clone(),
                        returning,
                        expr.span(),
                        depth,
                    )?
                } else {
                    self.guarded_candidates(&path.candidates, dst.clone(), returning, expr.span())?
                };
                self.emit(body);
                ended
            };
            if !nested_cleanup
                && arm_cleanup.is_none()
                && !path.binds.is_empty()
                && !ended
                && matches!(subject, Subject::Borrow(..))
            {
                self.release(self.scopes.len(), expr.span(), true)?;
            }
            let body = self.end_branch(ended);
            let state = std::mem::replace(&mut self.deferred, before.clone());
            let open = std::mem::replace(&mut self.opened, opened.clone());
            if !ended {
                states.push(state);
                opens.push(open);
            }
            cases.push(Arm {
                variant: owner.tag(&self.checked.sigs, index).to_owned(),
                binds: path.binds,
                body,
            });
        }
        let continuing = !states.is_empty();
        self.deferred = meet(states).unwrap_or(before);
        self.opened = self.agree(last_token(expr), opens)?.unwrap_or(opened);
        if owner == Discriminant::Bool {
            let place = match subject {
                Subject::InspectTags { place, .. } | Subject::Borrow(_, place) => place,
                _ => unreachable!("Boolean payload inspection"),
            };
            let [yes, no]: [Arm; 2] = cases
                .try_into()
                .map_err(|_| ny(expr.span(), "here", "an incomplete Boolean decision"))?;
            if let Some(names) = names {
                self.proof_event(ProofEvent::MatchNames(names), expr.span())?;
            }
            self.emit_conditional(
                Operand::Copy(place),
                yes.body,
                no.body,
                continuing,
                expr.span(),
            )?;
            return Ok(continuing);
        }
        self.emit_enum_match(
            expr,
            |arms| match subject {
                Subject::Value(value) => Stmt::CaseE(value, arms),
                Subject::Borrow(_, place) | Subject::InspectTags { place, .. } if share_fields => {
                    Stmt::CasePlace(proverb_core::CaseAccess::ShareBound, place, arms)
                }
                Subject::InspectTags { place, .. } => Stmt::CasePlace(
                    proverb_core::CaseAccess::Borrow(proverb_core::Mode::Shr),
                    place,
                    arms,
                ),
                Subject::Borrow(mode, place) => Stmt::CasePlace(
                    proverb_core::CaseAccess::Borrow(if mode == Mode::Mut {
                        proverb_core::Mode::Mut
                    } else {
                        proverb_core::Mode::Shr
                    }),
                    place,
                    arms,
                ),
                Subject::MoveBound(place, ..) => {
                    Stmt::CasePlace(proverb_core::CaseAccess::MoveBound, place, arms)
                }
            },
            cases,
            names,
            continuing,
        )?;
        Ok(continuing)
    }
}
