//! What a Proverb module may know of the Rust items that it uses, read from
//! rustc itself. The same job as `facade.py`, which reads rustdoc's JSON.
//!
//! Only what the module names is looked up, `std` included. An item that has
//! no Proverb form is left out, with the reason. A body is `loop {}`: the
//! checker reads the signature only, and Rust runs the real function.

use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::ty::print::PrintTraitRefExt;
use rustc_middle::ty::{self, GenericArg, GenericArgs, Ty, TyCtxt, TypeVisitableExt};
use rustc_span::{Symbol, sym};
use rustc_trait_selection::infer::InferCtxtExt;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

type Path = Vec<String>;
type Form<T> = Result<T, String>;

struct Generics {
    /// `<T: Ord, U>`, or nothing
    names: String,
    /// The closure type of each parameter that is one.
    closures: HashMap<Symbol, String>,
    /// Bounds on the parameters of the `impl` around a method.
    outer: Vec<(String, String)>,
}

/// The name that Proverb code gives Rust's `std`, since `std` is Proverb's.
const STD: &str = "rust_std";

pub struct Facade<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    text: &'a str,
    /// The own crate's modules that are written in Proverb.
    proverb: &'a [Path],
    files: BTreeMap<Path, (BTreeSet<String>, Vec<String>)>,
    placed: HashMap<DefId, (Path, String)>,
    queue: VecDeque<DefId>,
    /// The traits placed so far, and the pairs of a trait and a type that are done.
    traits: Vec<DefId>,
    answered: BTreeSet<String>,
    /// The lifetimes that are Proverb keys in the signature or type at hand;
    /// none where a key can't be named.
    keys: Option<Vec<ty::Region<'tcx>>>,
    /// The keys that were written.
    named: BTreeSet<String>,
    /// The parameters of an `impl`, as those of its type.
    rename: HashMap<GenericArg<'tcx>, GenericArg<'tcx>>,
    pub left_out: Vec<String>,
}

impl<'a, 'tcx> Facade<'a, 'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, text: &'a str, proverb: &'a [Path]) -> Self {
        Facade {
            tcx,
            text,
            proverb,
            files: BTreeMap::new(),
            placed: HashMap::new(),
            queue: VecDeque::new(),
            traits: Vec::new(),
            answered: BTreeSet::new(),
            keys: None,
            named: BTreeSet::new(),
            rename: HashMap::new(),
            left_out: Vec::new(),
        }
    }

    pub fn run(mut self) -> Form<(String, Vec<String>)> {
        for (path, name) in uses(self.text) {
            let Some(krate) = self.krate(&path[0]) else { continue };
            let mut whole = path[1..].to_vec();
            whole.push(name.clone());
            let id = self.find(krate, &whole)?;
            if !self.is_proverb(id) {
                self.place(id, path, name);
            }
        }
        // an implementation may name types and traits that are new
        loop {
            while let Some(id) = self.queue.pop_front() {
                self.emit(id)?;
            }
            self.implementations();
            if self.queue.is_empty() {
                break;
            }
        }
        let mut out = String::new();
        for (module, (uses, items)) in &self.files {
            // a module of a checked example is a directory
            let rest = &module[1..];
            let file = if rest.is_empty() { "lib".into() } else { rest.join("/") + "/mod" };
            out += &format!("// file: {}/{file}.prvb\n", module[0]);
            for line in uses.iter().chain(items) {
                out += line;
                out.push('\n');
            }
        }
        self.left_out.sort();
        self.left_out.dedup();
        Ok((out, self.left_out))
    }

    fn krate(&self, name: &str) -> Option<CrateNum> {
        let name = match name {
            "std" => return None,
            STD => "std",
            name => name,
        };
        if self.tcx.crate_name(LOCAL_CRATE).as_str() == name || name == "crate" {
            return Some(LOCAL_CRATE);
        }
        self.tcx.crates(()).iter().copied().find(|c| self.tcx.crate_name(*c).as_str() == name)
    }

    /// The item at a path, through re-exports.
    fn find(&self, krate: CrateNum, path: &[String]) -> Form<DefId> {
        let mut here = krate.as_def_id();
        for part in path {
            let children = match here.as_local() {
                Some(local) => self.tcx.module_children_local(local),
                None => self.tcx.module_children(here),
            };
            here = children
                .iter()
                .filter(|c| c.ident.as_str() == part)
                .find_map(|c| match c.res {
                    Res::Def(DefKind::Macro(_), _) => None,
                    Res::Def(_, id) => Some(id),
                    _ => None,
                })
                .ok_or_else(|| format!("no `{part}` in `{}`", self.tcx.def_path_str(here)))?;
        }
        Ok(here)
    }

    /// The path of an item, as Proverb code writes it.
    fn path(&self, id: DefId) -> (Path, String) {
        let krate = self.tcx.crate_name(id.krate).to_string();
        let mut path: Path = if id.is_local() {
            let data = self.tcx.def_path(id).data;
            std::iter::once(krate).chain(data.iter().map(|d| d.data.to_string())).collect()
        } else {
            self.tcx.def_path_str(id).split("::").map(String::from).collect()
        };
        if matches!(path[0].as_str(), "std" | "core" | "alloc") {
            path[0] = STD.into();
        }
        let name = path.pop().unwrap();
        (path, name)
    }

    fn is_proverb(&self, id: DefId) -> bool {
        id.is_local() && self.proverb.iter().any(|m| self.path(id).0[1..] == m[..])
    }

    fn place(&mut self, id: DefId, module: Path, name: String) -> (Path, String) {
        if let Some(at) = self.placed.get(&id) {
            return at.clone();
        }
        self.placed.insert(id, (module.clone(), name.clone()));
        self.queue.push_back(id);
        (module, name)
    }

    fn uses(&mut self, here: &Path, line: String) {
        self.files.entry(here.clone()).or_default().0.insert(line);
    }

    fn item(&mut self, here: &Path, text: String) {
        self.files.entry(here.clone()).or_default().1.push(text);
    }

    /// A nominal type, placed at its own path if it is new.
    fn type_name(&mut self, id: DefId, here: &Path) -> String {
        if self.tcx.is_diagnostic_item(sym::Option, id) || self.tcx.is_diagnostic_item(sym::Result, id) {
            return self.tcx.item_name(id).to_string();
        }
        let (path, name) = self.path(id);
        // a type of a Proverb module is the real one, not a copy
        let (module, name) =
            if self.is_proverb(id) { (path, name) } else { self.place(id, path, name) };
        if module != *here {
            self.uses(here, format!("use {}::{name};", module.join("::")));
        }
        name
    }

    /// `mode` says that a reference here is how a parameter is passed.
    fn ty(&mut self, t: Ty<'tcx>, here: &Path, mode: bool) -> Form<String> {
        Ok(match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Str => t.to_string(),
            ty::Param(p) => p.name.to_string(),
            ty::Slice(x) => format!("[{}]", self.ty(*x, here, false)?),
            ty::Tuple(xs) => {
                let xs: Vec<_> = xs.iter().map(|x| self.ty(x, here, false)).collect::<Form<_>>()?;
                format!("({})", xs.join(", "))
            }
            ty::Adt(def, args) => {
                let shown = self.shown_args(def.did(), *args);
                let types: Vec<_> =
                    shown.into_iter().map(|x| self.ty(x, here, false)).collect::<Form<_>>()?;
                let mut shown = args.regions().map(|r| self.key(r)).collect::<Form<Vec<_>>>()?;
                shown.extend(types);
                let name = self.type_name(def.did(), here);
                if shown.is_empty() { name } else { format!("{name}<{}>", shown.join(", ")) }
            }
            ty::Ref(r, x, m) if mode && !self.keys.as_ref().is_some_and(|k| k.contains(r)) => {
                format!("{}{}", if m.is_mut() { "&mut " } else { "&" }, self.ty(*x, here, false)?)
            }
            // a reference that is a value of its own
            ty::Ref(r, x, m) => {
                let name = if m.is_mut() { "RefMut" } else { "Ref" };
                let text = format!("{name}<{}, {}>", self.key(*r)?, self.ty(*x, here, false)?);
                self.uses(here, format!("use std::lifetime::{name};"));
                text
            }
            _ => return Err(format!("the type `{t}`")),
        })
    }

    /// The Proverb key of a lifetime.
    fn key(&mut self, r: ty::Region<'tcx>) -> Form<String> {
        if self.keys.as_ref().is_none_or(|k| !k.contains(&r)) {
            return Err(format!("a reference with the lifetime `{r}` here"));
        }
        let name = match r.kind() {
            ty::ReEarlyParam(p) => p.name.to_string(),
            ty::ReBound(_, b) => match b.kind {
                ty::BoundRegionKind::Named(id) if self.tcx.item_name(id).as_str() != "'_" => {
                    self.tcx.item_name(id).to_string()
                }
                _ => format!("k{}", b.var.as_u32()),
            },
            _ => return Err(format!("the lifetime `{r}`")),
        };
        let name = name.trim_start_matches('\'').replace('_', "k");
        self.named.insert(name.clone());
        Ok(name)
    }

    /// Type arguments, without those that are the parameter's default, such as
    /// the allocator of a `Vec`.
    fn shown_args(&self, owner: DefId, args: GenericArgs<'tcx>) -> Vec<Ty<'tcx>> {
        let generics = self.tcx.generics_of(owner);
        generics
            .own_params
            .iter()
            .filter_map(|p| {
                let x = args[p.index as usize].as_type()?;
                let default = p.default_value(self.tcx).map(|d| d.instantiate(self.tcx, args).skip_norm_wip());
                (default != Some(GenericArg::from(x))).then_some(x)
            })
            .collect()
    }

    /// The parameters of an item as arguments to itself, except that a
    /// parameter which stands where a type or trait has a default is replaced by
    /// the default. `on` is what the item belongs to: `Vec<T, A>`, or a trait.
    fn own_args(&self, item: DefId, on: Option<(DefId, GenericArgs<'tcx>)>) -> GenericArgs<'tcx> {
        let identity = GenericArgs::identity_for_item(self.tcx, item);
        let mut to = HashMap::new();
        if let Some((owner, args)) = on {
            for p in &self.tcx.generics_of(owner).own_params {
                if let Some(d) = p.default_value(self.tcx) {
                    let default = d.instantiate(self.tcx, args).skip_norm_wip();
                    same(args[p.index as usize], default, &mut to);
                }
            }
        }
        let to = |a| *to.get(&a).or(self.rename.get(&a)).unwrap_or(&a);
        self.tcx.mk_args_from_iter(identity.iter().map(to))
    }

    /// Type parameters, and the closure type of each `impl FnMut(..)`.
    fn generics(
        &mut self,
        id: DefId,
        args: GenericArgs<'tcx>,
        here: &Path,
    ) -> Form<Generics> {
        let mut bounds: BTreeMap<u32, Vec<ty::Clause<'tcx>>> = BTreeMap::new();
        for (clause, _) in self.tcx.clauses_of(id).instantiate(self.tcx, args) {
            let clause = clause.skip_norm_wip();
            let of = match clause.kind().skip_binder() {
                ty::ClauseKind::Trait(p) if self.is_sizedness(p.def_id()) => continue,
                ty::ClauseKind::Trait(p) => p.self_ty(),
                ty::ClauseKind::Projection(p) => p.projection_term.self_ty(),
                ty::ClauseKind::RegionOutlives(_) => {
                    return Err("a lifetime that has to outlive another".into());
                }
                _ => continue,
            };
            if let ty::Param(p) = of.kind() {
                bounds.entry(p.index).or_default().push(clause);
            }
        }
        let mut names = Vec::new();
        let mut closures = HashMap::new();
        let own = self.tcx.generics_of(id).own_params.iter().map(|p| p.index).collect::<BTreeSet<_>>();
        // bounds on the parameters of the `impl` that the method is in
        let mut outer = Vec::new();
        for (index, clauses) in &bounds {
            if !own.contains(index) && !clauses.is_empty() {
                let name = args[*index as usize].expect_ty().to_string();
                outer.push((name, self.bounds(clauses, here)?));
            }
        }
        for p in &self.tcx.generics_of(id).own_params {
            match p.kind {
                ty::GenericParamDefKind::Lifetime => continue,
                ty::GenericParamDefKind::Const { .. } => return Err("a const parameter".into()),
                ty::GenericParamDefKind::Type { .. } => {}
            }
            // replaced by its default
            if args[p.index as usize].as_type().is_none_or(|t| !t.is_param(p.index)) {
                continue;
            }
            match bounds.get(&p.index) {
                None => names.push(p.name.to_string()),
                Some(clauses) if clauses.iter().any(|c| self.is_closure(*c)) => {
                    let text = self.closure(clauses, here)?;
                    closures.insert(p.name, text);
                }
                Some(clauses) => names.push(format!("{}: {}", p.name, self.bounds(clauses, here)?)),
            }
        }
        let names = if names.is_empty() { String::new() } else { format!("<{}>", names.join(", ")) };
        Ok(Generics { names, closures, outer })
    }

    fn is_sizedness(&self, id: DefId) -> bool {
        let lang = self.tcx.lang_items();
        [lang.sized_trait(), lang.meta_sized_trait(), lang.pointee_sized_trait()].contains(&Some(id))
    }

    fn is_closure(&self, clause: ty::Clause<'tcx>) -> bool {
        matches!(clause.kind().skip_binder(), ty::ClauseKind::Trait(p) if self.tcx.is_fn_trait(p.def_id()))
    }

    /// `T: Ord + Hash`. Leaving a bound out would let Proverb pass a type that
    /// Rust refuses, so one without a form is an error.
    fn bounds(&mut self, clauses: &[ty::Clause<'tcx>], here: &Path) -> Form<String> {
        let mut out = Vec::new();
        for clause in clauses {
            match clause.kind().skip_binder() {
                ty::ClauseKind::Trait(p) => out.push(self.trait_name(p.trait_ref, here)?),
                _ => return Err(format!("the bound `{clause}`")),
            }
        }
        Ok(out.join(" + "))
    }

    fn trait_name(&mut self, of: ty::TraitRef<'tcx>, here: &Path) -> Form<String> {
        // `Self` is the first parameter
        let shown = self.shown_args(of.def_id, of.args);
        if shown.iter().any(|t| *t != of.self_ty()) || of.args.regions().next().is_some() {
            return Err(format!("the trait `{}`, which has parameters", of.print_only_trait_path()));
        }
        Ok(self.type_name(of.def_id, here))
    }

    /// Which types implement the traits that were named. rustc decides.
    fn implementations(&mut self) {
        let mut types: Vec<DefId> =
            self.placed.keys().copied().filter(|id| matches!(self.tcx.def_kind(*id), DefKind::Struct | DefKind::Enum)).collect();
        for id in self.tcx.hir_crate_items(()).definitions() {
            let id = id.to_def_id();
            if matches!(self.tcx.def_kind(id), DefKind::Struct | DefKind::Enum) && self.is_proverb(id) {
                types.push(id);
            }
        }
        types.sort_by_key(|id| self.path(*id));
        let own = vec![self.tcx.crate_name(LOCAL_CRATE).to_string(), "rust_traits".to_string()];
        for of in self.traits.clone() {
            let home = self.placed[&of].0.clone();
            for id in &types {
                let here = if id.is_local() { own.clone() } else { self.path(*id).0 };
                if self.answered.insert(format!("{of:?} {id:?}")) {
                    let t = self.tcx.type_of(*id).instantiate_identity().skip_norm_wip();
                    self.implementation(of, t, &here);
                }
            }
            if self.answered.insert(format!("{of:?}")) {
                let tcx = self.tcx;
                let c = &tcx.types;
                for t in [c.bool, c.char, c.u8, c.u16, c.u32, c.u64, c.u128, c.usize, c.i8, c.i16, c.i32, c.i64, c.i128, c.isize] {
                    if self.implements(of, t) {
                        self.implemented(of, "", &t.to_string(), &home);
                    }
                }
                for n in 2..=4 {
                    if self.implements(of, Ty::new_tup(tcx, &vec![c.u8; n])) {
                        let name = &self.placed[&of].1;
                        let p: Vec<_> = (0..n).map(|i| format!("T{i}")).collect();
                        let bounds: Vec<_> = p.iter().map(|p| format!("{p}: {name}")).collect();
                        self.implemented(of, &format!("<{}>", bounds.join(", ")), &format!("({})", p.join(", ")), &home);
                    }
                }
            }
        }
    }

    fn implements(&self, of: DefId, t: Ty<'tcx>) -> bool {
        // a trait's other parameters have a default here, which is `Self`
        let args = self.tcx.generics_of(of).own_params.iter().map(|_| GenericArg::from(t));
        let (infcx, env) =
            self.tcx.infer_ctxt().build_with_typing_env(ty::TypingEnv::fully_monomorphized());
        infcx.type_implements_trait(of, args, env).must_apply_modulo_regions()
    }

    fn implementation(&mut self, of: DefId, t: Ty<'tcx>, here: &Path) {
        let impls: Vec<_> = self.tcx.non_blanket_impls_for_ty(of, t).collect();
        for imp in &impls {
            let header = self.tcx.impl_trait_header(*imp);
            let trait_ref = header.trait_ref.instantiate_identity().skip_norm_wip();
            // one that is written in Proverb is there already
            if header.polarity != ty::ImplPolarity::Positive || self.is_proverb(*imp) {
                continue;
            }
            // first the allocator of a `Vec`, then what the trait is about, as in
            // `impl PartialEq<Vec<U>> for Vec<T>`
            let args = self.own_args(*imp, adt_of(trait_ref.self_ty()));
            let trait_ref = header.trait_ref.instantiate(self.tcx, args).skip_norm_wip();
            let more = self.own_args(*imp, Some((of, trait_ref.args)));
            let args = self.tcx.mk_args_from_iter(args.iter().map(|a| match a.as_type().map(|t| t.kind()) {
                Some(ty::Param(p)) => more[p.index as usize],
                _ => a,
            }));
            let trait_ref = header.trait_ref.instantiate(self.tcx, args).skip_norm_wip();
            // about another type, as in `impl PartialEq<str> for String`
            if trait_ref.args.types().any(|t| t != trait_ref.self_ty()) {
                continue;
            }
            let form = (|| {
                self.trait_name(trait_ref, here)?;
                let generics = self.generics(*imp, args, here)?;
                Ok::<_, String>((generics.names, self.ty(trait_ref.self_ty(), here, false)?))
            })();
            match form {
                Ok((generics, t)) => self.implemented(of, &generics, &t, here),
                Err(e) => self.left_out.push(format!("`{trait_ref}`: {e}")),
            }
        }
        // from an `impl<T: ..> Trait for T`
        if impls.is_empty() && !t.has_param() && self.implements(of, t) {
            let name = self.type_name(t.ty_adt_def().unwrap().did(), here);
            self.type_name(of, here);
            self.implemented(of, "", &name, here);
        }
    }

    fn implemented(&mut self, of: DefId, generics: &str, t: &str, here: &Path) {
        let name = self.placed[&of].1.clone();
        // the bodies are never run, as for any function here
        let bodies = self.members(of, here).join("\n");
        self.item(here, format!("impl{generics} {name} for {t} {{ {bodies} }}"));
    }

    /// The methods of a trait that the module calls.
    fn members(&mut self, of: DefId, here: &Path) -> Vec<String> {
        let mut out = Vec::new();
        for m in self.tcx.associated_item_def_ids(of).to_vec() {
            let name = self.tcx.item_name(m);
            if self.tcx.def_kind(m) != DefKind::AssocFn || !self.calls(name.as_str()) {
                continue;
            }
            let own = self.tcx.types.self_param;
            match self.signature(m, Some(own), here, "") {
                Ok((text, _)) => out.push(text.trim_start_matches("pub ").to_string()),
                Err(e) => self.left_out.push(format!("{}::{name}: {e}", self.tcx.item_name(of))),
            }
        }
        out
    }

    fn emit_trait(&mut self, id: DefId, here: &Path, name: &str) {
        self.traits.push(id);
        let mut supers = Vec::new();
        for (clause, _) in self.tcx.explicit_super_clauses_of(id).iter_identity_copied().map(|c| c.skip_norm_wip()) {
            if let ty::ClauseKind::Trait(p) = clause.kind().skip_binder()
                && !self.is_sizedness(p.def_id())
                // less is known without it, which refuses more
                && let Ok(name) = self.trait_name(p.trait_ref, here)
            {
                supers.push(name);
            }
        }
        let supers = if supers.is_empty() { String::new() } else { format!(": {}", supers.join(" + ")) };
        let members = self.members(id, here);
        let members: Vec<_> = members.iter().map(|m| m.replace(" { loop {} }", ";")).collect();
        self.item(here, format!("pub trait {name}{supers} {{ {} }}", members.join("\n")));
    }

    /// `FnMut(&A) -> B` is Proverb's closure type `|&A| -> B`. Not `Fn`: a
    /// Proverb closure may change what it captures.
    fn closure(&mut self, clauses: &[ty::Clause<'tcx>], here: &Path) -> Form<String> {
        let lang = self.tcx.lang_items();
        let mut inputs = None;
        let mut output = String::new();
        self.keys = None;
        for clause in clauses {
            match clause.kind().skip_binder() {
                ty::ClauseKind::Trait(p)
                    if [lang.fn_mut_trait(), lang.fn_once_trait()].contains(&Some(p.def_id())) =>
                {
                    let ty::Tuple(xs) = p.trait_ref.args.type_at(1).kind() else { unreachable!() };
                    let xs: Vec<_> = xs.iter().map(|x| self.ty(x, here, true)).collect::<Form<_>>()?;
                    inputs = Some(xs.join(", "));
                }
                ty::ClauseKind::Projection(p) if Some(p.def_id()) == lang.fn_once_output() => {
                    let t = p.term.expect_type();
                    if !t.is_unit() {
                        output = format!(" -> {}", self.ty(t, here, false)?);
                    }
                }
                _ => return Err(format!("the bound `{clause}`")),
            }
        }
        inputs.map(|xs| format!("|{xs}|{output}")).ok_or_else(|| "a bound".into())
    }

    fn signature(&mut self, id: DefId, self_ty: Option<Ty<'tcx>>, here: &Path, owner: &str) -> Form<(String, Vec<(String, String)>)> {
        let on = match self.tcx.trait_of_assoc(id) {
            Some(of) => Some((of, GenericArgs::identity_for_item(self.tcx, of))),
            None => self_ty.and_then(adt_of),
        };
        let args = self.own_args(id, on);
        let sig = self.tcx.fn_sig(id).instantiate(self.tcx, args).skip_binder();
        if sig.safety().is_unsafe() || self.tcx.asyncness(id).is_async() {
            return Err("`unsafe` or `async`".into());
        }
        let name = self.tcx.item_name(id);
        let Generics { names: generics, closures, outer } = self.generics(id, args, here)?;
        // A lifetime that is only how one parameter is passed is a mode. One that
        // is part of a type, or the type's own, is a key.
        let mut keys = Vec::new();
        for t in sig.inputs_and_output.iter() {
            let (outer, rest) = match t.kind() {
                ty::Ref(r, x, _) => (Some(*r), *x),
                _ => (None, t),
            };
            keys.extend(outer.filter(|r| matches!(r.kind(), ty::ReEarlyParam(_))));
            keys.extend(rest.walk().filter_map(|a| a.as_region()));
        }
        let of_type: Vec<_> = self_ty.into_iter().flat_map(|t| t.walk()).filter_map(|a| a.as_region()).collect();
        self.keys = Some(keys.clone());
        self.named.clear();
        let method = self.tcx.opt_associated_item(id).is_some_and(|a| a.is_method());
        let names = self.tcx.fn_arg_idents(id);
        let mut params = Vec::new();
        for (i, t) in sig.inputs().iter().enumerate() {
            if i == 0 && method {
                params.push(match t.kind() {
                    // to be called as `Vec::get(v, i)`
                    ty::Ref(r, x, _) if keys.contains(r) && Some(*x) == self_ty_of(self.tcx, self_ty, args) => {
                        format!("this: {}", self.ty(*t, here, false)?)
                    }
                    ty::Ref(_, x, m) if Some(*x) == self_ty_of(self.tcx, self_ty, args) => {
                        if m.is_mut() { "&mut self".into() } else { "&self".into() }
                    }
                    _ if Some(*t) == self_ty_of(self.tcx, self_ty, args) => "self".into(),
                    _ => return Err(format!("the receiver `{t}`")),
                });
                continue;
            }
            let text = match t.kind() {
                ty::Param(p) if closures.contains_key(&p.name) => closures[&p.name].clone(),
                _ => self.ty(*t, here, true)?,
            };
            let name = names.get(i).copied().flatten().map_or(format!("p{i}"), |n| n.to_string());
            params.push(format!("{name}: {text}"));
        }
        let ret = match sig.output().kind() {
            ty::Tuple(xs) if xs.is_empty() => String::new(),
            ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, args, .. }) => {
                format!(" -> {}", self.iterator(*def_id, *args, here, &format!("{owner}_{name}"))?)
            }
            // a place inside what a parameter lends
            ty::Ref(region, ..) if !keys.contains(region) => {
                let lent = |t: &Ty<'tcx>| matches!(t.kind(), ty::Ref(r, ..) if r == region);
                if !sig.inputs().iter().any(lent) {
                    return Err("a reference that no parameter lends".into());
                }
                format!(" -> {}", self.ty(sig.output(), here, true)?)
            }
            _ => format!(" -> {}", self.ty(sig.output(), here, false)?),
        };
        // Rust keeps every lifetime of a call alive through it
        let mut needs = Vec::new();
        let mut own = Vec::new();
        let outer_keys: Vec<_> = of_type.iter().filter_map(|r| self.key(*r).ok()).collect();
        for key in self.named.clone() {
            needs.push(format!("&Alive<{key}>"));
            if !outer_keys.contains(&key) {
                own.push(format!("{key}: Lifetime"));
            }
        }
        let needs = if needs.is_empty() {
            String::new()
        } else {
            self.uses(here, "use std::lifetime::Alive;".into());
            self.uses(here, "use std::lifetime::Lifetime;".into());
            format!(" needs({})", needs.join(", "))
        };
        let generics = with_keys(&own, &generics);
        Ok((format!("pub fn {name}{generics}({}){ret}{needs} {{ loop {{}} }}", params.join(", ")), outer))
    }

    /// `impl Iterator<Item = T>` is an iterator of a type of its own.
    fn iterator(&mut self, id: DefId, args: GenericArgs<'tcx>, here: &Path, name: &str) -> Form<String> {
        let item = self
            .tcx
            .item_bounds(id)
            .instantiate(self.tcx, args)
            .skip_norm_wip()
            .iter()
            .find_map(|c| match c.kind().skip_binder() {
                ty::ClauseKind::Projection(p) if self.tcx.item_name(p.def_id()).as_str() == "Item" => {
                    Some(p.term.expect_type())
                }
                _ => None,
            })
            .ok_or("`impl Trait` for a trait other than `Iterator`")?;
        // its lifetimes are those of the parts, which the call names
        let before = std::mem::take(&mut self.named);
        let item = self.ty(item, here, false)?;
        let keys: Vec<_> = self.named.iter().cloned().collect();
        self.named.extend(before);
        let declared: Vec<_> = keys.iter().map(|k| format!("{k}: Lifetime")).collect();
        let needs = match keys.as_slice() {
            [] => "()".to_string(),
            [key] => format!("Alive<{key}>"),
            _ => return Err("an iterator with several lifetimes".into()),
        };
        let whole = format!("{name}{}", with_keys(&keys, ""));
        self.uses(here, "use std::iter::Iterator;".into());
        self.uses(here, "use std::logical::ModelOf;".into());
        self.item(here, ITERATOR
            .replace("NAME", name)
            .replace("DECLARED", &with_keys(&declared, ""))
            .replace("KEYS", &with_keys(&keys, ""))
            .replace("NEEDS", &needs)
            .replace("ITEM", &item));
        Ok(whole)
    }

    fn emit(&mut self, id: DefId) -> Form<()> {
        let (here, name) = self.placed[&id].clone();
        match self.tcx.def_kind(id) {
            DefKind::Fn => {
                let (text, _) = self.signature(id, None, &here, "")?;
                self.item(&here, text);
                return Ok(());
            }
            DefKind::Struct | DefKind::Enum => {}
            DefKind::Trait => {
                self.emit_trait(id, &here, &name);
                return Ok(());
            }
            kind => return Err(format!("`{name}`, a {}", kind.descr(id))),
        }
        let t = self.tcx.type_of(id).instantiate_identity().skip_norm_wip();
        let def = t.ty_adt_def().unwrap();
        let args = self.own_args(id, adt_of(t));
        let names: Vec<String> = self.shown_args(id, ty::GenericArgs::identity_for_item(self.tcx, id))
            .iter()
            .filter(|x| args.types().any(|a| a == **x))
            .map(|x| x.to_string())
            .collect();
        let lives: Vec<_> = args.regions().collect();
        self.keys = Some(lives.clone());
        let lives = lives.into_iter().map(|r| self.key(r)).collect::<Form<Vec<_>>>()?;
        let declared: Vec<_> = lives.iter().map(|k| format!("{k}: Lifetime")).collect();
        let types = if names.is_empty() { String::new() } else { format!("<{}>", names.join(", ")) };
        let generics = with_keys(&lives, &types);
        let declares = with_keys(&declared, &types);
        let env = ty::TypingEnv::post_analysis(self.tcx, id);
        let copy = self.tcx.type_is_copy_modulo_regions(env, t);
        if !lives.is_empty() {
            if def.is_enum() {
                return Err(format!("`{name}`, an enum with a lifetime, which Proverb's compiler has no support for yet"));
            }
            // it may read through a reference that is dead in Proverb by then
            if t.needs_drop(self.tcx, env) {
                return Err(format!("`{name}`, which has a lifetime and is dropped by code of its own"));
            }
            self.uses(&here, "use std::lifetime::Lifetime;".into());
        }
        let body = if def.is_enum() {
            // `==` is left out: see the write-up on large enums
            let mut variants = Vec::new();
            for v in def.variants() {
                variants.push(match v.ctor_kind() {
                    Some(rustc_hir::def::CtorKind::Const) => v.name.to_string(),
                    Some(rustc_hir::def::CtorKind::Fn) => {
                        let fields: Vec<_> = v
                            .fields
                            .iter()
                            .map(|f| self.ty(f.ty(self.tcx, args).skip_norm_wip(), &here, false))
                            .collect::<Form<_>>()?;
                        format!("{}({})", v.name, fields.join(", "))
                    }
                    None => return Err(format!("the variant `{}`, whose fields have names", v.name)),
                });
            }
            format!("enum {name}{declares} {{ {} }}", variants.join(", "))
        } else {
            // nothing is known of its fields, so no two are proved equal
            format!("struct {name}{declares} {{ opaque: u64 }}")
        };
        let derive = if copy { "#[derive(Copy)]\n" } else { "" };
        self.item(&here, format!("{derive}pub {body}"));
        // Proverb has no `where`, so methods with other bounds are in an `impl` of their own
        let mut methods: BTreeMap<Vec<(String, String)>, Vec<String>> = BTreeMap::new();
        for (symbol, text) in
            [(sym::Clone, "clone(&self) -> Self"), (sym::PartialEq, "eq(&self, other: &Self) -> bool")]
        {
            let Some(of) = self.tcx.get_diagnostic_item(symbol).or(self.tcx.lang_items().eq_trait()) else { continue };
            let name = text.split('(').next().unwrap();
            if self.tcx.non_blanket_impls_for_ty(of, t).next().is_some() && self.text.contains(&format!(".{name}(")) {
                methods.entry(vec![]).or_default().push(format!("    pub fn {text} {{ loop {{}} }}"));
            }
        }
        for imp in self.tcx.inherent_impls(id).to_vec() {
            let self_ty = self.tcx.type_of(imp).instantiate_identity().skip_norm_wip();
            // `impl<U> Vec<U>` says what `impl<T> Vec<T>` does
            let own = GenericArgs::identity_for_item(self.tcx, id);
            self.rename = adt_of(self_ty).unwrap().1.iter().zip(own.iter()).filter(|(a, _)| is_param(*a)).collect();
            let (_, given) = adt_of(self_ty).unwrap();
            let shown = self.shown_args(id, given).into_iter().map(GenericArg::from);
            if let Some(a) = shown.chain(given.regions().map(GenericArg::from)).find(|a| !is_param(*a)) {
                let mut members = self.tcx.associated_item_def_ids(imp).iter();
                if members.any(|m| self.calls(self.tcx.item_name(*m).as_str())) {
                    self.left_out.push(format!("an `impl` of {name} for `{a}` only"));
                }
                continue;
            }
            for m in self.tcx.associated_item_def_ids(imp).to_vec() {
                if self.tcx.def_kind(m) != DefKind::AssocFn || !self.calls(self.tcx.item_name(m).as_str()) {
                    continue;
                }
                if self.tcx.lookup_stability(m).is_some_and(|s| s.is_unstable()) {
                    continue;
                }
                match self.signature(m, Some(self_ty), &here, &name) {
                    Ok((text, outer)) => methods.entry(outer).or_default().push(format!("    {text}")),
                    Err(e) => self.left_out.push(format!("{name}::{}: {e}", self.tcx.item_name(m))),
                }
            }
        }
        self.rename.clear();
        methods.entry(vec![]).or_default().extend(self.index(t, &here)?);
        for (outer, methods) in methods {
            if methods.is_empty() {
                continue;
            }
            let bounded: Vec<_> = names
                .iter()
                .map(|n| match outer.iter().find(|(of, _)| of == n) {
                    Some((_, bounds)) => format!("{n}: {bounds}"),
                    None => n.clone(),
                })
                .collect();
            let bounded = if names.is_empty() { String::new() } else { format!("<{}>", bounded.join(", ")) };
            let bounded = with_keys(&declared, &bounded);
            self.item(&here, format!("impl{bounded} {name}{generics} {{\n{}\n}}", methods.join("\n")));
        }
        Ok(())
    }

    /// `v[i]`, which panics if `i` is out of range, is `v.at(i)` in Proverb and
    /// asks for no proof.
    fn index(&mut self, t: Ty<'tcx>, here: &Path) -> Form<Vec<String>> {
        let ty::Adt(def, args) = t.kind() else { return Ok(vec![]) };
        let mut out = Vec::new();
        if self.tcx.is_diagnostic_item(sym::Vec, def.did()) {
            let x = self.ty(args.type_at(0), here, false)?;
            for (name, m) in [("at", "&"), ("at_mut", "&mut ")] {
                if self.calls(name) {
                    out.push(format!("    pub fn {name}({m}self, i: usize) -> {m}{x} {{ loop {{}} }}"));
                }
            }
        }
        Ok(out)
    }

    fn calls(&self, name: &str) -> bool {
        [".", ":"].iter().any(|dot| self.text.contains(&format!("{dot}{name}(")))
    }
}

/// Which parameters of `a` have to be replaced for it to be `b`.
fn same<'tcx>(a: GenericArg<'tcx>, b: GenericArg<'tcx>, to: &mut HashMap<GenericArg<'tcx>, GenericArg<'tcx>>) {
    let (Some(x), Some(y)) = (a.as_type(), b.as_type()) else { return };
    match (x.kind(), y.kind()) {
        _ if x == y => {}
        (ty::Param(_), _) => {
            to.insert(a, b);
        }
        (ty::Adt(d, xs), ty::Adt(e, ys)) if d == e => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                same(x, y, to);
            }
        }
        _ => {}
    }
}

fn is_param(a: GenericArg<'_>) -> bool {
    a.as_type().is_some_and(|t| matches!(t.kind(), ty::Param(_)))
        || a.as_region().is_some_and(|r| matches!(r.kind(), ty::ReEarlyParam(_)))
}

/// `<k: Lifetime>` and `<T>` as one list.
fn with_keys(keys: &[String], types: &str) -> String {
    match types.strip_prefix('<') {
        _ if keys.is_empty() => types.to_string(),
        Some(rest) => format!("<{}, {rest}", keys.join(", ")),
        None => format!("<{}>", keys.join(", ")),
    }
}

fn adt_of<'tcx>(t: Ty<'tcx>) -> Option<(DefId, GenericArgs<'tcx>)> {
    match t.kind() {
        ty::Adt(def, args) => Some((def.did(), *args)),
        _ => None,
    }
}

fn self_ty_of<'tcx>(tcx: TyCtxt<'tcx>, t: Option<Ty<'tcx>>, args: GenericArgs<'tcx>) -> Option<Ty<'tcx>> {
    t.map(|t| ty::EarlyBinder::bind(tcx, t).instantiate(tcx, args).skip_norm_wip())
}

const ITERATOR: &str = "pub struct NAMEDECLARED { opaque: u64 }
implDECLARED Iterator for NAMEKEYS {
    type Item = ITEM;
    type Needs = NEEDS;
    type NeedsMut = ();
    logic fn step(b: ModelOf<Self>, i: ModelOf<Option<ITEM>>, a: ModelOf<Self>) -> Prop { true }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { true }
    logic fn within_start(o: ModelOf<Self>) -> @(unfold!(Self::within(o, o))) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, i: ModelOf<Option<ITEM>>, a: ModelOf<Self>,
        w: @(unfold!(Self::within(o, b))), s: @(unfold!(Self::step(b, i, a)))) -> @(unfold!(Self::within(o, a))) { _ }
    fn next(&mut self) -> (i: Option<ITEM>) needs(&NEEDS, &mut ())
        gives(@(unfold!(Self::step(self, i, final!(self))))) { loop {} }
}";

/// Every `use a::b::{C, D};` line, as (`a::b`, `C`).
fn uses(text: &str) -> Vec<(Path, String)> {
    let mut out = Vec::new();
    for line in text.lines().filter_map(|l| l.strip_prefix("use ")?.strip_suffix(';')) {
        let Some((path, names)) = line.rsplit_once("::") else { continue };
        let path: Path = path.split("::").map(String::from).collect();
        for name in names.trim_matches(['{', '}']).split(',') {
            if !name.trim().is_empty() {
                out.push((path.clone(), name.trim().to_string()));
            }
        }
    }
    out
}
