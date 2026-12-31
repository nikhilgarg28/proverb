//! The permissions an entry finds part by part (`perm.tuple.parts`), and those
//! that a `Merged` holds in one of its sides (`perm.merged`).
use super::*;
use std::collections::VecDeque;

/// The places of one argument, and what joins them ([`c::Join`]). Each
/// internal join has its proofs in `proofs`, in the order the joins
/// appear in `shape`.
#[derive(Default)]
pub(super) struct PlaceGroup {
    pub ps: Vec<c::Place>,
    pub shape: Vec<c::Join>,
    pub proofs: Vec<Vec<c::Tm>>,
}

impl PlaceGroup {
    /// The argument that lends them in the borrowed mode `m`.
    pub fn arg(self, m: t::Mode) -> c::Arg {
        let PlaceGroup {
            ps,
            shape,
            mut proofs,
        } = self;
        while proofs.last().is_some_and(Vec::is_empty) {
            proofs.pop();
        }
        let flat = proofs.is_empty()
            && shape.len() == ps.len() + 1
            && shape.last() == Some(&c::Join::Tuple(ps.len()));
        match m {
            t::Mode::Mut => c::Arg::Muts {
                ps,
                shape: if flat { vec![] } else { shape },
            },
            _ if flat => c::Arg::Shrs { ps },
            _ => c::Arg::Group {
                ps,
                shape: shape.into_iter().map(c::Join::arity).collect(),
                proofs,
            },
        }
    }
}

/// What serves a part of an entry.
#[derive(Clone)]
enum Part {
    Held(Held),
    /// A place that a `using` block holds (`ops.using.needs`).
    Place(c::Place),
    Unit,
    /// A new permission of this ambient type.
    Ambient(t::TyId),
}

/// The parts of an entry in order, and what joins them.
#[derive(Default, Clone)]
pub(super) struct Parts {
    parts: Vec<Part>,
    shape: Vec<c::Join>,
}

/// A part that a call takes from a `Merged` that the body borrows by `&mut`.
struct Want {
    from: Held,
    ty: t::TyId,
    mode: t::Mode,
    /// The entry it is for, by its position in the callee's `needs`.
    slot: usize,
    /// The side of that entry it is for, where the entry is a `Merged`.
    side: Option<Vec<u32>>,
}

/// How a call takes parts from a `Merged`: all of them from one side, so the
/// call's parts are listed first and then each has its place.
enum FromSides {
    Listing(Vec<Want>),
    /// The parts, in the order they were listed.
    Listed(VecDeque<Held>),
}

/// The lookup of the entries of one call.
pub(super) struct Lookup {
    pub used: Reserved,
    /// The first so many of `used` are what accessor calls still hold.
    pub held: usize,
    sides: FromSides,
}

/// The entry that a part is looked up for: [`Want::slot`] and [`Want::side`].
#[derive(Clone)]
struct For {
    slot: usize,
    side: Option<Vec<u32>>,
}

impl Parts {
    /// An entry that `held` serves as a whole.
    pub fn whole(held: Held) -> Parts {
        Parts {
            parts: vec![Part::Held(held)],
            shape: vec![c::Join::Place],
        }
    }

    /// The permissions in scope that serve parts of it.
    pub fn held(&self) -> impl Iterator<Item = &Held> {
        self.parts.iter().filter_map(|part| match part {
            Part::Held(held) => Some(held),
            _ => None,
        })
    }
}

impl Body<'_> {
    /// The components of a tuple, or the sides of a `Merged`, and what joins
    /// them.
    fn components(&self, ty: t::TyId) -> Option<(c::Join, &[t::TyId])> {
        match self.tys.d.ty(ty) {
            t::Ty::Tuple(parts) if !parts.is_empty() => Some((c::Join::Tuple(parts.len()), parts)),
            t::Ty::Adt { path, args, .. } => {
                let decl = self.tys.env.structs.get(self.tys.d.path_of(*path))?;
                decl.merged.then_some((c::Join::Merged, args))
            }
            _ => None,
        }
    }

    /// Whether an entry of this type has components, which a call may find
    /// one by one.
    fn has_parts(&self, ty: t::TyId) -> bool {
        self.components(ty).is_some()
    }

    /// Whether `ty` is a `Merged`.
    fn merged(&self, ty: t::TyId) -> bool {
        matches!(self.components(ty), Some((c::Join::Merged, _)))
    }

    /// Start the lookup of the entries `needs`. What the call takes from the sides of a
    /// `Merged` is decided here, since it depends on all of the entries.
    pub(super) fn lookup(
        &mut self,
        node: t::NodeId,
        needs: &[t::Entry],
        used: Reserved,
    ) -> R<Lookup> {
        let held = used.entries.len();
        let mut found = Lookup {
            used,
            held,
            sides: FromSides::Listed(VecDeque::new()),
        };
        if !self.borrows_merged() {
            return Ok(found);
        }
        let mut listing = Lookup {
            used: found.used.clone(),
            held,
            sides: FromSides::Listing(vec![]),
        };
        for (slot, q) in ordered_entries(needs) {
            let t::Entry::Perm { ty, mode, explicit } = q else {
                continue;
            };
            if !self.tys.value_entry(*ty) {
                continue;
            }
            match explicit {
                Some(x) => listing.used.entries.push(((*x).into(), *mode)),
                None => drop(self.entry_parts(node, *ty, *mode, slot, &mut listing)?),
            }
        }
        if let FromSides::Listing(wants) = listing.sides {
            found.sides = FromSides::Listed(self.choose_sides(node, wants)?);
        }
        Ok(found)
    }

    /// Whether the body has a `Merged` that it borrows by `&mut`.
    fn borrows_merged(&self) -> bool {
        let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.tys.d.kind else {
            return false;
        };
        let mut pending: Vec<t::TyId> = (f.needs.iter())
            .filter(|n| n.mode == t::Mode::Mut)
            .map(|n| n.ty)
            .collect();
        while let Some(ty) = pending.pop() {
            match self.components(ty) {
                Some((c::Join::Merged, _)) => return true,
                Some((_, parts)) => pending.extend(parts),
                None => {}
            }
        }
        false
    }

    /// The place of each of `wants`: all that a call takes from one `Merged`
    /// comes from the first side that has all of it. If it is all for one
    /// entry that is a `Merged` itself, each side of that entry is served by
    /// itself.
    fn choose_sides(&mut self, node: t::NodeId, wants: Vec<Want>) -> R<VecDeque<Held>> {
        let mut out = vec![None; wants.len()];
        for i in 0..wants.len() {
            if out[i].is_some() {
                continue;
            }
            let from = &wants[i].from;
            let all = || wants.iter().enumerate().filter(|(_, w)| w.from == *from);
            let apart = all().all(|(_, w)| w.slot == wants[i].slot && w.side.is_some());
            let group: Vec<usize> = all()
                .filter(|(_, w)| !apart || w.side == wants[i].side)
                .map(|(j, _)| j)
                .collect();
            let sides = self.sides_at(from);
            let mut served = None;
            for side in &sides {
                served = self.serve_from(node, &wants, &group, side)?;
                if served.is_some() {
                    break;
                }
            }
            let Some(served) = served else {
                return Err(self.tys.sides_apart(node, wants[i].ty));
            };
            for (j, held) in group.into_iter().zip(served) {
                out[j] = Some(held);
            }
        }
        Ok(out.into_iter().flatten().collect())
    }

    /// A part of `side` for each of the wants `group`, if it has them all.
    fn serve_from(
        &mut self,
        node: t::NodeId,
        wants: &[Want],
        group: &[usize],
        side: &Held,
    ) -> R<Option<Vec<Held>>> {
        let mut taken = Reserved::default();
        for &j in group {
            let Want { ty, mode, .. } = wants[j];
            let eligible = self.eligible_entries(node, ty, mode, &taken)?;
            let Some(held) = eligible.into_iter().find(|h| side.contains(h)) else {
                return Ok(None);
            };
            taken.entries.push((held, mode));
        }
        Ok(Some(taken.entries.into_iter().map(|(h, _)| h).collect()))
    }

    /// The sides of the `Merged` at `at`. One that is a `Merged` itself is its
    /// own sides in place.
    fn sides_at(&self, at: &Held) -> Vec<Held> {
        let mut out = vec![];
        let mut pending = vec![(at.clone(), self.held_ty(at))];
        while let Some((at, ty)) = pending.pop() {
            match self.components(ty) {
                Some((c::Join::Merged, sides)) => {
                    let sides = sides.iter().enumerate();
                    pending.extend(sides.map(|(i, &ty)| (at.part(i), ty)).rev());
                }
                _ => out.push(at),
            }
        }
        out
    }

    fn held_ty(&self, held: &Held) -> t::TyId {
        held.path
            .iter()
            .fold(self.f_local_ty(held.local), |ty, &i| {
                self.components(ty)
                    .map_or(ty, |(_, parts)| parts[i as usize])
            })
    }

    /// The outermost `Merged` that has `held` in one of its sides, where it
    /// is borrowed by `&mut`.
    fn merged_with(&self, held: &Held) -> Option<Held> {
        if held.path.is_empty() || self.need_mode(held.local) != Some(t::Mode::Mut) {
            return None;
        }
        (0..held.path.len())
            .map(|n| Held {
                local: held.local,
                path: held.path[..n].to_vec(),
            })
            .find(|at| self.merged(self.held_ty(at)))
    }

    /// How the function borrows or takes its `needs` entry `local`.
    fn need_mode(&self, local: t::LocalId) -> Option<t::Mode> {
        let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.tys.d.kind else {
            return None;
        };
        f.needs.iter().find(|n| n.local == local).map(|n| n.mode)
    }

    /// The parts that lookup finds in `local`, each with its type: those of
    /// the tuple that an entry of this function borrows (`perm.tuple.parts`),
    /// for no more than its own borrow allows.
    pub(super) fn parts_held(&self, local: t::LocalId, mode: t::Mode) -> Vec<(Held, t::TyId)> {
        let lends = match self.need_mode(local) {
            Some(t::Mode::Mut) => mode != t::Mode::Val,
            Some(t::Mode::Shr) => mode == t::Mode::Shr,
            _ => false,
        };
        if !lends {
            return vec![];
        }
        let mut out = vec![];
        let mut pending = vec![(Held::from(local), self.f_local_ty(local))];
        while let Some((held, ty)) = pending.pop() {
            if let Some((_, parts)) = self.components(ty) {
                let parts = parts.iter().enumerate();
                pending.extend(parts.map(|(i, &part)| (held.part(i), part)).rev());
            }
            if !held.path.is_empty() {
                out.push((held, ty));
            }
        }
        out
    }

    pub(super) fn held_place(&self, held: &Held) -> c::Place {
        let mut ty = self.f_local_ty(held.local);
        held.path
            .iter()
            .fold(self.entry_place(held.local), |p, &i| {
                let (join, parts) = self.components(ty).expect("a part of a type with parts");
                ty = parts[i as usize];
                c::Place::Field {
                    p: Box::new(p),
                    f: join.part(i as usize),
                }
            })
    }

    /// The permission in scope that serves an entry of type `ty` borrowed or
    /// moved as `m`, which the call does not write. With none free, a borrow
    /// takes one that is held: the checker says what holds it. What an
    /// accessor's call took is no value to move, so there a move has none in
    /// scope.
    fn find_free(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        m: t::Mode,
        entry: &For,
        lookup: &mut Lookup,
    ) -> R<Option<Held>> {
        if let Some(found) = self.find_entry(node, ty, m, &lookup.used)? {
            return Ok(Some(found));
        }
        if let Some(found) = self.find_in_side(node, ty, m, entry, lookup)? {
            return Ok(Some(found));
        }
        let from = if m == t::Mode::Val { 0 } else { lookup.held };
        let any = Reserved {
            entries: lookup.used.entries[from..].to_vec(),
            ..Reserved::default()
        };
        let found = self.find_entry(node, ty, m, &any)?;
        if let Some(found) = &found
            && self.kept_by_block(&self.held_place(found))
        {
            return Err(self.tys.held_by_block(node, ty));
        }
        Ok(found)
    }

    /// Whether a `using` block entered here keeps `place` from its body
    /// (`ops.using.needs`).
    fn kept_by_block(&self, place: &c::Place) -> bool {
        let Some(at) = root(place) else {
            return false;
        };
        (self.alias_holds.iter())
            .filter(|(_, h)| self.block_keeps.contains(h))
            .any(|(_, h)| (self.held_from.get(h)).is_some_and(|from| from.iter().any(|x| x == at)))
    }

    /// The part of type `ty` that the call takes from the `Merged` that came
    /// into scope last among those that have one.
    fn find_in_side(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        mode: t::Mode,
        entry: &For,
        lookup: &mut Lookup,
    ) -> R<Option<Held>> {
        if matches!(&lookup.sides, FromSides::Listed(all) if all.is_empty()) {
            return Ok(None);
        }
        let lent = Reserved {
            places: lookup.used.places.clone(),
            ..Reserved::default()
        };
        let eligible = self.eligible_entries(node, ty, mode, &lent)?;
        let Some(from) = eligible.iter().find_map(|held| self.merged_with(held)) else {
            return Ok(None);
        };
        Ok(match &mut lookup.sides {
            FromSides::Listing(wants) => {
                wants.push(Want {
                    from: from.clone(),
                    ty,
                    mode,
                    slot: entry.slot,
                    side: entry.side.clone(),
                });
                Some(from)
            }
            FromSides::Listed(all) => all.pop_front(),
        })
    }

    /// What serves the entry of type `ty` at `slot`, borrowed or moved as `m`:
    /// one permission, or one for each of its parts.
    pub(super) fn entry_parts(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        m: t::Mode,
        slot: usize,
        lookup: &mut Lookup,
    ) -> R<Parts> {
        let mut out = Parts::default();
        let entry = For {
            slot,
            side: self.merged(ty).then(Vec::new),
        };
        self.find_parts(node, ty, m, entry, lookup, &mut out)?;
        Ok(out)
    }

    fn find_parts(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        m: t::Mode,
        entry: For,
        lookup: &mut Lookup,
        out: &mut Parts,
    ) -> R<()> {
        // a shared tuple may be lent as one place, one lent by `&mut` is found
        // by its parts
        let found = match m == t::Mode::Mut && self.has_parts(ty) {
            true => None,
            false => self.find_free(node, ty, m, &entry, lookup)?,
        };
        let part = if let Some(found) = found {
            lookup.used.entries.push((found.clone(), m));
            Part::Held(found)
        } else if m != t::Mode::Val
            && let Some((join, parts)) = self.components(ty)
        {
            let parts = parts.to_vec();
            let merged = join == c::Join::Merged;
            // each side of a `Merged` is served as if the others were not
            // there
            let before = lookup.used.entries.len();
            let mut taken = vec![];
            for (i, part) in parts.into_iter().enumerate() {
                let mut entry = entry.clone();
                if merged && let Some(side) = &mut entry.side {
                    side.push(i as u32);
                }
                self.find_parts(node, part, m, entry, lookup, out)?;
                if merged {
                    taken.extend(lookup.used.entries.split_off(before));
                }
            }
            lookup.used.entries.extend(taken);
            out.shape.push(join);
            return Ok(());
        } else if self.tys.unit_entry(ty) {
            Part::Unit
        } else if self.ambient(ty) {
            Part::Ambient(ty)
        } else {
            return Err(self.unmet_entry(node, ty, m, lookup)?);
        };
        out.parts.push(part);
        out.shape.push(c::Join::Place);
        Ok(())
    }

    /// The places in scope that serve `parts`, for a hold of each to replace.
    pub(super) fn held_parts<'p>(&self, parts: &'p mut Parts) -> Vec<&'p mut c::Place> {
        let mut out = vec![];
        for part in &mut parts.parts {
            if let Part::Held(held) = part {
                *part = Part::Place(self.held_place(held));
            }
            if let Part::Place(place) = part {
                out.push(place);
            }
        }
        out
    }

    /// The argument that passes `parts` for an entry of type `ty`, borrowed or
    /// moved as `m`.
    pub(super) fn pass_parts(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        m: t::Mode,
        parts: Parts,
    ) -> R<c::Arg> {
        let mut ps = Vec::with_capacity(parts.parts.len());
        for part in parts.parts {
            ps.push(match part {
                Part::Held(held) => self.held_place(&held),
                Part::Place(place) => place,
                Part::Unit if m == t::Mode::Val => {
                    let o = c::Operand::Const { c: c::Const::Unit };
                    return Ok(c::Arg::Val { o });
                }
                Part::Unit => self.unit_place(),
                Part::Ambient(ty) => self.ambient_place(node, ty)?,
            });
        }
        if m == t::Mode::Mut {
            ps.iter().for_each(|p| self.wrote(p));
        }
        if parts.shape == [c::Join::Place]
            && let Some(p) = ps.pop()
        {
            return Ok(match m {
                t::Mode::Shr => c::Arg::Shr { p },
                t::Mode::Mut => c::Arg::Mut { p },
                // a Copy entry is copied, as any argument of its type
                t::Mode::Val
                    if {
                        let ty = self.tys.ty(self.st, node, ty)?;
                        self.copy(&ty)
                    } =>
                {
                    c::Arg::Val {
                        o: c::Operand::Copy { p },
                    }
                }
                t::Mode::Val => {
                    self.moved(node, &p)?;
                    c::Arg::Val {
                        o: c::Operand::Move { p },
                    }
                }
            });
        }
        Ok(PlaceGroup {
            ps,
            shape: parts.shape,
            proofs: Vec::new(),
        }
        .arg(m))
    }

    /// The places of the argument `e`, written as `(&a, &b)` or
    /// `Merged(&a, &b)`, evaluated from left to right, with a proof about
    /// them at its level where one is written (`values.place.tuple.proofs`).
    /// Something evaluated `later` may write what they read
    /// ([`Self::place_before`]).
    pub(super) fn group_written(
        &mut self,
        e: &t::Expr,
        later: bool,
        group: &mut PlaceGroup,
    ) -> R<()> {
        let t::ExprKind::PlaceTuple { parts, merged, .. } = &e.kind else {
            let p = self.place_before(e, later)?;
            if let Some(parts) = self.yielded_parts(&p) {
                group.shape.extend(parts.iter().map(|_| c::Join::Place));
                group.shape.push(c::Join::Tuple(parts.len()));
                group.proofs.push(vec![]);
                group.ps.extend(parts);
            } else {
                group.ps.push(p);
                group.shape.push(c::Join::Place);
            }
            return Ok(());
        };
        let mut proofs = vec![];
        let mut arity = 0;
        let last = parts.iter().rposition(may_write);
        for (i, p) in parts.iter().enumerate() {
            if t::is_evidence(&self.tys.d.tys, p.ty) {
                proofs.push(self.logic_id(p)?);
                continue;
            }
            // An empty tuple of places, not merged, is a unit place: Core
            // reads an arity of 0 as a place.
            if let t::ExprKind::PlaceTuple {
                parts: inner,
                merged: false,
                ..
            } = &p.kind
                && inner.is_empty()
            {
                group.ps.push(self.unit_place());
                group.shape.push(c::Join::Place);
                arity += 1;
                continue;
            }
            self.group_written(p, later || last.is_some_and(|last| i < last), group)?;
            arity += 1;
        }
        group.shape.push(match *merged {
            true => c::Join::Merged,
            false => c::Join::Tuple(arity),
        });
        group.proofs.push(proofs);
        Ok(())
    }

    /// Why nothing serves an entry of type `ty`: the permission that would has
    /// been taken for another entry of the call, or there is none.
    fn unmet_entry(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        m: t::Mode,
        lookup: &Lookup,
    ) -> R<Unsupported> {
        let any = Reserved {
            entries: lookup.used.entries[..lookup.held].to_vec(),
            ..Reserved::default()
        };
        Ok(match self.find_entry(node, ty, m, &any)? {
            Some(_) => self.tys.taken_entry(node, ty),
            None => self.tys.missing_entry(node, ty, m),
        })
    }

    /// Of the permissions `eligible`, latest first, the one that serves an
    /// entry: the unnamed one that came last, else the named one that came
    /// last (`fn.contract.find.choice`). What a `Merged` has in a side is
    /// looked for only where there is no other ([`Self::find_in_side`]).
    pub(super) fn choose_entry(&self, eligible: Vec<Held>) -> Option<Held> {
        let mut outside = eligible
            .into_iter()
            .filter(|held| self.merged_with(held).is_none())
            .peekable();
        let first = outside.peek().cloned();
        outside
            .find(|held| self.locals[held.local.0 as usize].name == "_")
            .or(first)
    }
}

impl Held {
    /// Its component, or side, `i`.
    fn part(&self, i: usize) -> Held {
        Held {
            local: self.local,
            path: [&self.path[..], &[i as u32]].concat(),
        }
    }

    /// Whether `other` is this or a part of it.
    fn contains(&self, other: &Held) -> bool {
        self.local == other.local && other.path.starts_with(&self.path)
    }
}

impl Types<'_> {
    /// A call takes from several sides of a `Merged`.
    fn sides_apart(&self, node: t::NodeId, ty: t::TyId) -> Unsupported {
        Unsupported {
            node,
            construct: "a call that takes from several sides of a `Merged`".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: SourceMessage::SidesApart(self.written(ty).into()),
                help: "The sides of a `Merged` may be the same permission. \
                       Add what this call takes to this function's `needs` by itself, \
                       or use one side at a time."
                    .into(),
            }),
        }
    }
}
