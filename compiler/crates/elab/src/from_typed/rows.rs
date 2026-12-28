//! What one declaration gives the tables of its program. Assembling a
//! whole program and replacing the rows of an edit both start from this.
use super::*;
use proverb_core::proof_kernel::{Definition, Inductive};

/// The rows of one declaration, in the order of its program's tables.
#[derive(Default)]
pub(super) struct Rows {
    /// a contract's adapter stands before its function
    pub fns: Vec<(String, c::FnSig)>,
    pub bodies: Vec<c::SharedBody>,
    pub statics: Vec<c::StaticDecl>,
    pub structs: Vec<c::StructDecl>,
    pub enums: Vec<c::EnumDecl>,
    /// without the signatures of its members, which their own declarations
    /// give
    pub r#trait: Option<c::TraitDecl>,
    /// what it gives its trait, as the declaration of a member
    pub member: Option<Declared>,
    /// under the path of the implementation, which has no other name
    pub r#impl: Option<(String, c::Impl)>,
    pub definitions: Vec<Definition>,
    pub restated: Option<Restated>,
    pub inductives: Vec<Inductive>,
    pub bound: Vec<(String, c::BoundDecl)>,
    /// the traits that can have an instance at a large carrier beside them
    pub candidates: Vec<c::TraitDecl>,
    /// Whether it and the rest of its program make such instances together:
    /// those are rows of no declaration ([`semantic_memory`]).
    pub shared: bool,
    pub origins: Vec<FnOrigins>,
    /// the primitive operations that its body calls
    pub prims: BTreeMap<String, c::FnSig>,
    /// What needs the search before it is a row.
    pub unfilled: Unfilled,
}

/// The parts of a declaration that leave proofs to the search.
#[derive(Default)]
pub(super) struct Unfilled {
    pub definitions: Vec<Pending>,
    /// written once the definitions that it uses are admitted
    pub decider: Option<PendingDecider>,
    pub proposition: Option<props::PendingProp>,
    /// of the last signature among the rows
    pub signature: Vec<holes::Hole>,
}

impl Unfilled {
    pub fn is_empty(&self) -> bool {
        self.definitions.is_empty()
            && self.decider.is_none()
            && self.proposition.is_none()
            && self.signature.is_empty()
    }
}

/// The adapter that proves a trait's own contract from the one a logical
/// member restates.
pub(super) struct Restated {
    pub name: String,
    adapter: Box<(c::TmTree, c::TmTree)>,
}

impl Restated {
    /// It as a definition, which `env` has the types for.
    pub fn lowered(&self, st: &mut Store, env: &Env, node: t::NodeId) -> R<Definition> {
        let mut lower = |term| {
            c::tree::lower_closed_at(st, env.type_decls(), term)
                .or_else(|_| unsupported(node, "a restated logical member"))
        };
        Ok(Definition {
            name: self.name.clone(),
            r#type: lower(&self.adapter.0)?,
            value: lower(&self.adapter.1)?,
            opaque_body: true,
        })
    }
}

/// A trait's member, by its declaration.
#[derive(Clone, PartialEq)]
pub(super) struct Declared {
    lead: Vec<c::TyParam>,
    /// with the receiver `Self` and the trait's parameters left free
    pub sig: c::FnSig,
    /// Whether it has a body: that body is the trait's default, a function
    /// over `Self` and the trait's parameters (`core.check.trait`).
    pub default: bool,
}

impl Rows {
    pub fn of(
        env: &Env,
        d: &t::TypedDecl,
        identity: Option<proverb_types::identity::Identity>,
        elaborated: Elaborated,
    ) -> R<Rows> {
        let mut rows = Rows::default();
        let path = d.path_of(d.path);
        if let Some(m) = env.members.get(path)
            && !env.logic_decls.contains(path)
        {
            let member = Declared::of(d, m, &elaborated)?;
            let default = member.default;
            rows.member = Some(member);
            if !default {
                return Ok(rows);
            }
        } else if let t::DeclKind::LogicFn(f) = &d.kind
            && let Some(def) = env.logic_fns.get(path)
        {
            rows.unfilled.decider = PendingDecider::of(d, f);
            if let Some(adapter) = &def.adapter {
                rows.restated = Some(Restated {
                    name: restate::name(path),
                    adapter: adapter.clone(),
                });
            }
            rows.origins
                .extend(FnOrigins::of_logic_fn(identity, d, f, def));
        }
        match elaborated {
            Elaborated::Fn(f) => {
                rows.origins.push(FnOrigins::of_function(identity, d, &f));
                let ElabFn {
                    adapter,
                    name,
                    sig,
                    body,
                    origins: _,
                    prims,
                    strings,
                    sig_holes,
                    unwritten: _,
                } = *f;
                rows.prims = prims;
                let texts = strings.iter().map(|(name, value)| text_place(name, value));
                rows.statics.extend(texts);
                if let Some(pair) = adapter {
                    let restate::Adapter { sig, body, origins } = *pair;
                    rows.fns.push((origins.name.clone(), sig));
                    rows.bodies.push(Arc::new((origins.name, body)));
                }
                rows.bodies.extend(body);
                rows.unfilled.signature = sig_holes;
                rows.fns.push((name, sig));
            }
            Elaborated::Static(s) => {
                rows.origins.push(FnOrigins::of_static(identity, d, &s));
                rows.statics.push(s);
            }
            Elaborated::Struct(s, special) => {
                rows.structs.extend(special.map(|special| *special));
                rows.structs.push(s);
            }
            Elaborated::Enum(e) => rows.enums.push(e),
            Elaborated::Trait(t, interface, deciders) => {
                if env.semantic_traits.contains(path) {
                    rows.candidates.push(t.clone());
                }
                rows.r#trait = Some(t);
                rows.inductives.extend(interface);
                rows.definitions.extend(deciders);
            }
            Elaborated::Impl(i) => rows.r#impl = Some((path.to_owned(), i)),
            Elaborated::Definitions(ds, later) => {
                rows.definitions.extend(ds);
                rows.unfilled.definitions = later;
            }
            Elaborated::Inductive(i) => rows.inductives.push(i),
            Elaborated::Prop(prop) => rows.unfilled.proposition = Some(*prop),
            Elaborated::Bound(b) => {
                if d.lang.as_deref() == Some("charter") {
                    rows.candidates
                        .extend(b.iter().filter_map(|(_, bound)| match bound {
                            c::BoundDecl::Trait { d } => Some((**d).clone()),
                            _ => None,
                        }));
                }
                rows.bound = b;
            }
            Elaborated::Nothing => {}
        }
        rows.shared = !rows.candidates.is_empty()
            || env.semantic_access.contains(path)
            || (rows.r#impl.as_ref()).is_some_and(|(_, i)| i.r#trait.starts_with("$semantic."));
        Ok(rows)
    }
}

impl Declared {
    fn of(d: &t::TypedDecl, m: &Member, elaborated: &Elaborated) -> R<Declared> {
        let Elaborated::Fn(f) = elaborated else {
            return unsupported(d.node, "this kind of trait member");
        };
        if !f.sig_holes.is_empty() {
            return unsupported(
                d.node,
                "a trait member whose contract leaves proofs to find",
            );
        }
        let mut sig = f.sig.clone();
        if sig.type_params.len() < m.trait_arity {
            return unsupported(d.node, "a trait member without its trait's types");
        }
        let lead = sig.type_params.drain(..m.trait_arity).collect();
        // the trait's indices are the trait's binders, not the member's
        // (`core.check.trait`)
        if sig.generic.len() < m.trait_indices {
            return unsupported(d.node, "a trait member without its trait's indices");
        }
        sig.generic.drain(..m.trait_indices);
        Ok(Declared {
            lead,
            sig,
            default: f.body.is_some(),
        })
    }
}

/// Complete a trait with what the declarations of its members give it.
pub(super) fn join(
    row: &mut c::TraitDecl,
    d: &t::TypedDecl,
    mut member: impl FnMut(&str) -> Option<Declared>,
) {
    let t::DeclKind::Trait(tr) = &d.kind else {
        unreachable!("only a trait declaration elaborates to a trait");
    };
    debug_assert_eq!(row.name, d.path_of(d.path));
    for (name, path) in &tr.members {
        let path = d.path_of(*path);
        if let Some(Declared { sig, default, lead }) = member(path) {
            if !default
                && lead
                    .iter()
                    .zip(c::kernel::lead_at(row, vec![]))
                    .any(|(p, q)| {
                        p.copy != q.copy
                            || p.maybe_linear != q.maybe_linear
                            || p.phantom != q.phantom
                            || p.bounds.len() > q.bounds.len()
                    })
            {
                row.member_bounds.push((name.clone(), lead));
            }
            row.members.push((name.clone(), sig));
            if default {
                row.defaults.push((name.clone(), path.to_owned()));
            }
        }
    }
}
