//! What an elaboration view says under the name of a declaration. A session
//! takes it back when the declaration, or one that its header names, is
//! another one, and adds what the declaration says now.
use super::*;
use proverb_core::chapter13::lookup::Named;
use proverb_core::chapter13::snaps::SnapDecl;
use std::collections::HashSet;

/// Every table of [`Env`], by what its rows are filed under. A new table
/// must be named here.
macro_rules! said {
    (
        maps { $($map:ident: $value:ty,)+ }
        sets { $($set:ident,)+ }
        rest { $($rest:ident,)+ }
    ) => {
        /// All that a view says under one name.
        pub(super) struct Said {
            $($map: Option<$value>,)+
            $($set: bool,)+
        }

        impl Env {
            fn take(&mut self, name: &str) -> Said {
                // what the maps and the sets do not hold: see `withdraw`
                let Env { $($map: _,)+ $($set: _,)+ $($rest: _,)+ } = &*self;
                Said {
                    $($map: self.$map.remove(name),)+
                    $($set: self.$set.remove(name),)+
                }
            }

            fn put(&mut self, name: String, said: Said) {
                $(if let Some(value) = said.$map {
                    self.$map.insert(name.clone(), value);
                })+
                $(if said.$set {
                    self.$set.insert(name.clone());
                })+
            }

            /// Whether the maps and the sets say the same of a name as
            /// before.
            pub(super) fn still_says(&self, name: &str, said: &Said) -> bool {
                c::exactly(|| {
                    $(self.$map.get(name) == said.$map.as_ref())&&+
                        $(&& self.$set.contains(name) == said.$set)+
                })
            }
        }
    };
}

said! {
    maps {
        members: Member,
        structs: StructFields,
        snap_shapes: SnapShape,
        enums: Vec<(String, usize)>,
        logical_adts: LogicalAdt,
        models: LogicalAdt,
        logic_fns: LogicDef,
        logic_types: LogicSignature,
        prelude_fns: String,
        gives: GiveCounts,
        simple_supers: Vec<String>,
        trait_bounds: TraitBounds,
        bound_traits: Vec<Vec<String>>,
        interfaces: Interface,
        contract_calls: BTreeMap<String, restate::Calls<restate::Input>>,
        impl_members: BTreeMap<String, String>,
        supers_met: Vec<String>,
        impl_indices: Vec<ImplIndex>,
        runtime_params: Vec<String>,
        used_params: used_params::UsedParams,
        exact_params: used_params::ExactParams,
        param_indices: Vec<Option<ParamIndices>>,
        dependent_results: DependentResult,
        result_tuples: results::ResultTuple,
        source_logic: bool,
        law_calls: (String, String, restate::Calls<c::TmTree>),
        runtime_calls: restate::Calls<restate::Input>,
        witnesses: (c::TmTree, Vec<c::TmTree>),
        super_witnesses: Vec<(String, c::TmTree)>,
        assoc_terms: Vec<(String, [c::TmTree; 8])>,
        logic_wheres: Vec<(String, String)>,
        field_keys: String,
        fn_proofs: (Vec<String>, Vec<c::TmTree>),
        logic_generics: Vec<LogicGeneric>,
        trait_assocs: Vec<String>,
        indexed_assocs: Vec<String>,
        refused_supers: String,
        copy_assocs: Vec<String>,
        logical_assocs: Vec<String>,
        observations: c::TmTree,
        logical_args: Vec<(c::Tm, c::TmTree)>,
        own_models: OwnModel,
        props: props::PropInfo,
        decided_by: String,
        statics: Static,
        no_snapshot: no_snapshot::NoSnapshot,
    }
    sets {
        perms,
        drop_fns,
        accessors,
        element_projections,
        tuple_accessors,
        unreachable_fns,
        logic_decls,
        restated,
        own_model_fns,
        own_holders,
        large_types,
        semantic_access,
        byte_views,
        semantic_traits,
        decidable,
        unnamed,
    }
    // The ordered rows, what goes with `field_keys`, what is computed from the
    // others, and what only language items say, which no session follows.
    rest {
        pointer_width,
        scalar_align,
        big_endian,
        field_witnesses,
        awaited,
        lifted_models,
        funext_fn,
        memory_bound,
        adts,
        snaps,
        model_inductives,
        pow_fn,
        ptr_addr,
        option_addr,
        decidable_eq,
        list_get,
        byte_fits,
        reads_bytes,
        slice_reads_bytes,
        slice_bound,
        value_size,
        layout_align,
        fungible,
        scope_trait,
        scope_trait_mut,
        bound,
        exists,
        opened,
    }
}

/// The name of the model of a run-time struct or enum.
pub(super) fn model_name(path: &str) -> String {
    format!("{path}.model")
}

/// What a view said under some names.
pub(super) struct Withdrawn {
    pub said: Vec<(String, Said)>,
    structs: Vec<c::StructDecl>,
    enums: Vec<c::EnumDecl>,
    snaps: Vec<SnapDecl>,
    models: Vec<proverb_core::proof_kernel::Inductive>,
}

impl Withdrawn {
    /// The models of run-time structs and enums among them.
    pub fn models(&self) -> impl Iterator<Item = &proverb_core::proof_kernel::Inductive> {
        self.models.iter()
    }

    /// The snapshot types among them.
    pub fn snaps(&self) -> impl Iterator<Item = &SnapDecl> {
        self.snaps.iter()
    }
}

impl Env {
    /// Take back all that the view says under these names, none of which a
    /// library has.
    pub(super) fn withdraw(&mut self, names: &[String]) -> Withdrawn {
        fn rows<T: Named>(rows: &mut LayeredVec<T>, names: &HashSet<String>) -> Vec<T> {
            let mut out = vec![];
            if !names.is_empty() {
                rows.retain(|row| {
                    let stays = !names.contains(row.name());
                    if !stays {
                        out.push(row.clone());
                    }
                    stays
                });
            }
            out
        }
        // Any of them may be a helper that was opened, or be named in one.
        if !names.is_empty() {
            self.opened = OpenedHelpers::default();
        }
        let mut structs = HashSet::new();
        let mut enums = HashSet::new();
        let mut snaps = HashSet::new();
        let mut models = HashSet::new();
        let said = names.iter().map(|name| {
            let said = self.take(name);
            if let Some(key) = &said.field_keys {
                self.field_witnesses.remove(key);
            }
            if said.models.is_some() {
                models.insert(model_name(name));
            }
            if said.snap_shapes.is_some() {
                snaps.insert(name.clone());
            }
            if said.structs.is_some() {
                structs.insert(name.clone());
            }
            if said.enums.is_some() {
                enums.insert(name.clone());
            }
            (name.clone(), said)
        });
        Withdrawn {
            said: said.collect(),
            structs: rows(&mut self.adts.0, &structs),
            enums: rows(&mut self.adts.1, &enums),
            snaps: rows(&mut self.snaps, &snaps),
            models: rows(&mut self.model_inductives, &models),
        }
    }

    /// Say again what [`Env::withdraw`] took back.
    pub(super) fn restore(&mut self, withdrawn: Withdrawn) {
        for (name, said) in withdrawn.said {
            if let Some(key) = &said.field_keys {
                self.field_witnesses.insert(key.clone(), name.clone());
            }
            self.put(name, said);
        }
        self.adts.0.extend(withdrawn.structs);
        self.adts.1.extend(withdrawn.enums);
        self.snaps.extend(withdrawn.snaps);
        self.model_inductives.extend(withdrawn.models);
    }

    /// Whether two views say the same, whatever the order of their rows: a
    /// session puts the row of a new declaration last.
    pub(super) fn agrees(&self, other: &Env) -> bool {
        fn ordered(env: &Env) -> Env {
            fn by_name<T: Named>(rows: &mut LayeredVec<T>) {
                rows.make_mut().sort_by(|a, b| a.name().cmp(b.name()));
            }
            let mut env = env.clone();
            by_name(&mut env.adts.0);
            by_name(&mut env.adts.1);
            by_name(&mut env.snaps);
            by_name(&mut env.model_inductives);
            env
        }
        c::exactly(|| ordered(self) == ordered(other))
    }
}
