//! What the Proverb program uses of its Rust crates, read from rustc, and how
//! each function crosses.
use crate::form::{Form, Room, Variant};
use rustc_ast::attr::AttributeExt;
use rustc_hir::def::{CtorKind, DefKind, Res};
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::ty::{self, GenericArg, GenericArgs, Ty, TyCtxt, TypeFoldable, TypeVisitableExt};
use rustc_span::{Symbol, sym};
use rustc_trait_selection::infer::InferCtxtExt;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

type Answer<T> = Result<T, String>;

pub struct Param {
    pub name: String,
    pub form: Form,
    /// `&`, `&mut`, or nothing. One with a key is a `Ref<k, T>`.
    pub mode: &'static str,
}

/// A parameter that Rust calls: a closure, or a trait that the program implements.
pub struct Callback {
    pub param: String,
    /// The Proverb trait, and its methods.
    pub of: String,
    pub methods: Vec<Method>,
    /// `Some`: the Rust trait and how it is passed. `None`: a closure.
    pub rust_trait: Option<(String, &'static str)>,
    pub exclusive: bool,
}

pub struct Method {
    pub name: String,
    pub exclusive: bool,
    pub params: Vec<Param>,
    pub ret: Form,
}

pub enum Arg {
    Plain(Param),
    Call(Callback),
}

pub struct Function {
    pub name: String,
    /// The Rust function to call, with its type arguments.
    pub rust: String,
    pub args: Vec<Arg>,
    pub ret: Form,
    /// The first parameter is `self`.
    pub method: bool,
    /// Proverb's claims about lifetimes, for rustc to check.
    pub check: String,
    /// From `#[proverb::needs(..)]`: the permissions, and the reason if there is one.
    pub needs: Option<(Vec<String>, String)>,
    /// It returns a future, and the call waits for what that gives.
    pub waits: bool,
    /// One more instance of a function that crosses already, for another type.
    pub again: bool,
    /// Its crate uses Tokio, so it may start a task or open a socket.
    pub enters: bool,
}

pub struct Handle {
    pub name: String,
    pub rust: String,
    pub keys: Vec<String>,
    pub send: bool,
    /// Its destructor may read what it borrows.
    pub drops: bool,
    pub enters: bool,
    pub room: Room,
    pub functions: Vec<Function>,
}

#[derive(Default)]
pub struct Facts {
    /// Uses of `#[proverb::needs(..)]` that can't be right.
    pub wrong: Vec<String>,
    pub handles: Vec<Handle>,
    pub mirrors: Vec<(Form, Vec<Function>, bool)>,
    pub functions: Vec<Function>,
    /// The program's names, by module: `regex` has `Error` for `regex_Error`.
    pub names: BTreeMap<String, Vec<(String, String)>>,
    pub left_out: Vec<String>,
    /// For `proverb bridge show`: the items asked for, the ones of them that can't
    /// cross, and the modules beside them.
    pub shown: BTreeSet<String>,
    pub refused: Vec<(String, String)>,
    pub modules: Vec<String>,
    /// Those of them that return a future.
    pub left_out_async: BTreeSet<String>,
    /// Traits that the program names, whose methods its types get.
    pub traits: BTreeSet<String>,
    /// Tokio, if it is among the crates, and each crate that uses it.
    pub tokio: BTreeSet<String>,
    /// The name of Tokio in the program.
    pub runtime: String,
}

/// What the program uses, one to a line: `use regex::Regex`, a path below `rust`;
/// `maybe a::b`, one that may be no Rust item; `call find`, a name after `.` or
/// `::`; `tokio reqwest`, a crate that uses Tokio; and `runtime tokio`, the name of
/// Tokio itself. With `show regex`, the bridge is for a person who asks what the
/// crate, module or item has: every method counts as called. `count regex` asks how
/// much of a whole crate crosses.
#[derive(Clone, Default)]
pub struct Used {
    paths: Vec<(Vec<String>, bool)>,
    called: BTreeSet<String>,
    tokio: BTreeSet<String>,
    runtime: String,
    show: Option<Vec<String>>,
    pub count: Vec<String>,
    /// With `show`: the modules inside too, each item once.
    deep: bool,
}

impl Used {
    pub fn read(text: &str) -> Self {
        let mut used = Self::default();
        for (what, name) in text.lines().filter_map(|l| l.split_once(' ')) {
            match what {
                "use" | "maybe" => used
                    .paths
                    .push((name.split("::").map(String::from).collect(), what == "use")),
                "call" => drop(used.called.insert(name.into())),
                "show" => used.show = Some(name.split("::").map(String::from).collect()),
                "count" => used.count.push(name.into()),
                "runtime" => used.runtime = name.into(),
                "tokio" => drop(used.tokio.insert(name.into())),
                _ => {}
            }
        }
        used
    }

    /// The same, for all that one crate has.
    pub fn whole(&self, name: &str) -> Self {
        Self {
            show: Some(vec![name.into()]),
            deep: true,
            ..self.clone()
        }
    }
}

pub struct Reader<'tcx> {
    tcx: TyCtxt<'tcx>,
    used: Used,
    facts: Facts,
    /// Types that were given a name, without their lifetimes.
    named: HashMap<Ty<'tcx>, String>,
    taken: BTreeMap<String, Ty<'tcx>>,
    queue: VecDeque<Ty<'tcx>>,
    keys: Vec<(ty::Region<'tcx>, String)>,
    /// Every public method counts as called, to see how much could cross.
    everything: bool,
    traits: Vec<DefId>,
    /// The crates of the types that the program names.
    crates: HashSet<CrateNum>,
}

impl<'tcx> Reader<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, mut used: Used) -> Self {
        let tokio = std::mem::take(&mut used.tokio);
        let runtime = std::mem::take(&mut used.runtime);
        let used_show = used.show.is_some();
        Reader {
            tcx,
            used,
            facts: Facts {
                tokio,
                runtime,
                ..Facts::default()
            },
            named: HashMap::new(),
            taken: BTreeMap::new(),
            queue: VecDeque::new(),
            keys: vec![],
            traits: vec![],
            crates: HashSet::new(),
            everything: used_show || std::env::var_os("PROVERB_BRIDGE_SURVEY").is_some(),
        }
    }

    fn in_tokio(&self, name: &str) -> bool {
        self.facts.tokio.contains(name)
    }

    pub fn run(mut self) -> Facts {
        let mut items = BTreeMap::new();
        let show = self.used.show.take();
        if let Some(path) = &show {
            match self.find(path) {
                Ok(Some((id, length))) => {
                    items.insert(path[..length].to_vec(), id);
                }
                Ok(None) if self.used.deep => self.all_inside(path, &mut items),
                Ok(None) => drop(self.inside(path, &mut items)),
                Err(e) => self.facts.wrong.push(format!("{}\t{e}", path.join("::"))),
            }
            self.facts.shown = items.keys().map(|path| path.join("::")).collect();
        }
        for (path, certain) in std::mem::take(&mut self.used.paths) {
            let found = match self.find(&path) {
                Ok(found) => Ok(found.map(|(id, length)| (id, path[..length].to_vec()))),
                Err(e) => self.find_form(&path).map(Some).ok_or(e),
            };
            match found {
                Ok(Some((id, path))) => {
                    self.used.called.extend(path.last().cloned());
                    items.insert(path, id);
                }
                Err(e) if certain => self.facts.wrong.push(format!("{}\t{e}", path.join("::"))),
                _ => {}
            }
        }
        // types first, so that a name of the program is the name of the type
        let mut functions = Vec::new();
        let mut asked = HashSet::new();
        for (path, id) in items {
            let whole = path.join("::");
            let (name, path) = path.split_last().expect("a crate and an item");
            let module = path.join("::");
            let wrong = |e: String| format!("{whole}\t{e}");
            let known = match self.tcx.def_kind(id) {
                DefKind::Struct | DefKind::Enum | DefKind::TyAlias => {
                    // type parameters that have a default take it
                    let args = ty::GenericArgs::for_item(self.tcx, id, |p, before| {
                        p.default_value(self.tcx).map_or_else(
                            || self.tcx.mk_param_from_def(p),
                            |d| d.instantiate(self.tcx, before).skip_norm_wip(),
                        )
                    });
                    let t = self
                        .tcx
                        .type_of(id)
                        .instantiate(self.tcx, args)
                        .skip_norm_wip();
                    let t = self.plain(self.tcx.expand_free_alias_tys(t));
                    self.crates.extend(t.ty_adt_def().map(|d| d.did().krate));
                    if t.has_non_region_param() {
                        self.facts.wrong.push(wrong(format!("`{name}` has type parameters. Give one instance a name, with `pub type` in a Rust crate")));
                        continue;
                    }
                    if t.is_adt()
                        && self.mirror(t).is_none()
                        && let Err(why) = self.room(t)
                    {
                        self.facts.wrong.push(wrong(why));
                        continue;
                    }
                    let known = self.name(t, Some(name));
                    // An alias for an `Option` doesn't make its methods the crate's.
                    let krate = t.ty_adt_def().map(|d| d.did().krate);
                    if !self.used.deep || krate.is_some_and(|k| !self.in_std(k)) {
                        asked.insert(t);
                    }
                    known
                }
                DefKind::Fn => {
                    // two crates may have a function of one name
                    let same = functions.iter().any(|(_, known, _)| known == name);
                    let known = if same {
                        whole.replace("::", "_")
                    } else {
                        name.clone()
                    };
                    functions.push((id, known.clone(), whole.clone()));
                    known
                }
                DefKind::Trait => {
                    self.traits.push(id);
                    self.facts.traits.insert(name.clone());
                    name.clone()
                }
                kind => {
                    self.facts.wrong.push(wrong(format!(
                        "`{name}` is {}, which has no Proverb form",
                        kind.descr(id)
                    )));
                    continue;
                }
            };
            self.facts
                .names
                .entry(module)
                .or_default()
                .push((name.clone(), known));
        }
        for (id, name, whole) in functions {
            let args = self.tcx.mk_args(&[]);
            let before = self.facts.left_out.len();
            let found = self.function(id, args, &name, None);
            if found.is_empty() {
                let why = self.facts.left_out[before..]
                    .first()
                    .cloned()
                    .unwrap_or("it has no Proverb form".into());
                self.facts.wrong.push(format!("{whole}\t{why}"));
            }
            // `use rust::rand::random_u32`
            if let Some((module, plain)) = whole.rsplit_once("::") {
                let names = self.facts.names.entry(module.into()).or_default();
                for form in found.iter().filter(|form| form.again) {
                    let added = form.name.strip_prefix(&name).unwrap_or_default();
                    names.push((format!("{plain}{added}"), form.name.clone()));
                }
            }
            self.facts.functions.extend(found);
        }
        if show.is_some() && !self.facts.shown.is_empty() {
            // What can't cross is part of the answer.
            for wrong in std::mem::take(&mut self.facts.wrong) {
                let (whole, why) = wrong.split_once('\t').expect("a path and a reason");
                self.facts.shown.remove(whole);
                self.facts.refused.push((whole.into(), why.into()));
            }
        }
        self.needs_on_traits();
        while let Some(t) = self.queue.pop_front() {
            // a survey is of the crates that the program names, not of all that they return
            let krate = t.ty_adt_def().map(|d| d.did().krate);
            let everything = self.everything;
            self.everything &= match &show {
                // Types may return new types without end, as iterators do.
                Some(_) => asked.contains(&t),
                None => krate.is_some_and(|k| self.crates.contains(&k)),
            };
            self.members(t);
            self.everything = everything;
        }
        self.facts.left_out.sort();
        self.facts.left_out.dedup();
        self.facts
    }

    /// The function `random` for `random_u32`, one of its forms.
    fn find_form(&mut self, path: &[String]) -> Option<(DefId, Vec<String>)> {
        let (form, module) = path.split_last()?;
        let (id, plain) = form.rmatch_indices('_').find_map(|(at, _)| {
            let plain = [module, &[form[..at].to_string()]].concat();
            let (id, length) = self.find(&plain).ok()??;
            let whole = length == plain.len() && self.tcx.def_kind(id) == DefKind::Fn;
            whole.then_some((id, plain))
        })?;
        self.used.called.insert(form.clone());
        Some((id, plain))
    }

    /// The item at the start of a path below `rust`, and the length of its own
    /// path: `regex::Regex::new` starts with a type. Nothing if it ends at a module.
    fn find(&self, path: &[String]) -> Answer<Option<(DefId, usize)>> {
        let mut here = LOCAL_CRATE.as_def_id();
        for (i, part) in path.iter().enumerate() {
            let last = i + 1 == path.len();
            let children = match here.as_local() {
                Some(local) => self.tcx.module_children_local(local),
                None => self.tcx.module_children(here),
            };
            let plain = part.strip_suffix('_').filter(|word| clean(word) == *part);
            let part = plain.unwrap_or(part);
            let named = || {
                children
                    .iter()
                    .filter(|c| c.ident.as_str() == part && c.vis.is_public())
            };
            let module = named().find_map(|c| match c.res {
                Res::Def(DefKind::Mod, id) => Some(id),
                _ => None,
            });
            let item = named().find_map(|c| match c.res {
                Res::Def(DefKind::Macro(_) | DefKind::Mod, _) => None,
                Res::Def(_, id) => Some(id),
                _ => None,
            });
            // `tokio::fs::read` is a function, and also the module that it is in
            here = match (module, item) {
                (Some(module), None) => module,
                (Some(module), Some(_)) if !last => module,
                (_, Some(item)) => return Ok(Some((item, i + 1))),
                (None, None) if i == 0 => return Err(format!("no Rust crate `{part}` is listed")),
                (None, None) => {
                    return Err(format!("no public `{part}` in `{}`", path[..i].join("::")));
                }
            };
        }
        Ok(None)
    }

    fn in_std(&self, krate: CrateNum) -> bool {
        ["std", "core", "alloc"].contains(&self.tcx.crate_name(krate).as_str())
    }

    /// The same for the modules in it too. An item that has several paths is there once.
    fn all_inside(&mut self, path: &[String], items: &mut BTreeMap<Vec<String>, DefId>) {
        let mut seen = HashSet::new();
        let mut open = VecDeque::from([path.to_vec()]);
        while let Some(path) = open.pop_front() {
            for (whole, id) in self.inside(&path, items) {
                if !self.in_std(id.krate) && seen.insert(id) {
                    open.push_back(whole);
                }
            }
        }
        // the shortest path stays
        let mut by_length: Vec<_> = std::mem::take(items).into_iter().collect();
        by_length.sort_by_key(|(path, _)| path.len());
        let mut seen = HashSet::new();
        items.extend(by_length.into_iter().filter(|(_, id)| seen.insert(*id)));
    }

    /// The public items of a module. Gives the modules in it, which it also names.
    fn inside(
        &mut self,
        path: &[String],
        items: &mut BTreeMap<Vec<String>, DefId>,
    ) -> Vec<(Vec<String>, DefId)> {
        let mut modules = vec![];
        let mut here = LOCAL_CRATE.as_def_id();
        for part in path {
            let children = match here.as_local() {
                Some(local) => self.tcx.module_children_local(local),
                None => self.tcx.module_children(here),
            };
            let module = children.iter().find_map(|c| match c.res {
                Res::Def(DefKind::Mod, id) if c.ident.as_str() == part => Some(id),
                _ => None,
            });
            here = module.unwrap_or(here);
        }
        for c in self.tcx.module_children(here) {
            let whole = [path, &[c.ident.to_string()]].concat();
            let hidden = |id| self.tcx.is_doc_hidden(id);
            match c.res {
                Res::Def(DefKind::Mod, id) if c.vis.is_public() && !hidden(id) => {
                    self.facts.modules.push(whole.join("::"));
                    modules.push((whole, id));
                }
                Res::Def(
                    DefKind::Struct
                    | DefKind::Enum
                    | DefKind::TyAlias
                    | DefKind::Fn
                    | DefKind::Trait,
                    id,
                ) if c.vis.is_public() && !hidden(id) => {
                    items.insert(whole, id);
                }
                _ => {}
            }
        }
        modules
    }

    /// Without its lifetimes: the shim forgets them, and Proverb keeps them.
    fn plain(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        ty::fold_regions(self.tcx, t, |_, _| self.tcx.lifetimes.re_static)
    }

    fn rust(&self, t: Ty<'tcx>) -> String {
        crate::named!(self.plain(t).to_string())
    }

    fn name(&mut self, t: Ty<'tcx>, wanted: Option<&str>) -> String {
        let t = self.plain(t);
        if let Some(name) = self.named.get(&t) {
            return name.clone();
        }
        let own = self.short(t);
        let mut name = wanted.map_or_else(|| own.clone(), String::from);
        if self.taken.contains_key(&name)
            || ["Option", "Result", "Rust", "Str", "Bytes"].contains(&name.as_str())
        {
            let krate = t.ty_adt_def().map_or("rust".into(), |d| {
                self.tcx.crate_name(d.did().krate).to_string()
            });
            name = format!("{krate}_{own}");
            // Tokio's channels have three different `RecvError`
            for i in 2.. {
                if !self.taken.contains_key(&name) {
                    break;
                }
                name = format!("{krate}_{own}_{i}");
            }
        }
        self.taken.insert(name.clone(), t);
        self.named.insert(t, name.clone());
        self.queue.push_back(t);
        name
    }

    /// `HashMap<String, u32>` is `HashMap_String_u32`, unless the program names it.
    fn short(&self, t: Ty<'tcx>) -> String {
        match t.kind() {
            ty::Adt(def, args) => {
                let mut out = self.tcx.item_name(def.did()).to_string();
                for x in self.shown_args(def.did(), *args) {
                    out += "_";
                    out += &self.short(x);
                }
                out
            }
            _ => t
                .to_string()
                .chars()
                .filter(|c| c.is_alphanumeric())
                .collect(),
        }
    }

    fn shown_args(&self, owner: DefId, args: GenericArgs<'tcx>) -> Vec<Ty<'tcx>> {
        let own = &self.tcx.generics_of(owner).own_params;
        own.iter()
            .filter_map(|p| {
                let x = args[p.index as usize].as_type()?;
                let default = p
                    .default_value(self.tcx)
                    .map(|d| d.instantiate(self.tcx, args).skip_norm_wip());
                (default != Some(GenericArg::from(x))).then_some(x)
            })
            .collect()
    }

    fn key(&self, r: ty::Region<'tcx>) -> Option<String> {
        self.keys
            .iter()
            .find(|(k, _)| *k == r)
            .map(|(_, name)| name.clone())
    }

    /// Pairs of lifetimes in a type, of which the first has to outlive the second.
    fn outlives(&self, t: Ty<'tcx>, pairs: &mut Vec<(ty::Region<'tcx>, ty::Region<'tcx>)>) {
        let tcx = self.tcx;
        for t in t.walk().filter_map(|part| part.as_type()) {
            match t.kind() {
                ty::Ref(r, x, _) if !r.is_bound() => pairs.extend(free(*x).map(|long| (long, *r))),
                ty::Adt(def, args) => {
                    // with those that rustc infers from the fields
                    for (clause, _) in tcx.clauses_of(def.did()).instantiate(tcx, *args) {
                        let clause = clause.skip_norm_wip();
                        match clause.kind().skip_binder() {
                            ty::ClauseKind::RegionOutlives(o) => pairs.push((o.0, o.1)),
                            ty::ClauseKind::TypeOutlives(o) => {
                                pairs.extend(free(o.0).map(|long| (long, o.1)));
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// How a type crosses. A lifetime without a key is only how a parameter is passed.
    fn form(&mut self, t: Ty<'tcx>) -> Answer<Form> {
        let form = match t.kind() {
            ty::Bool => Form::Scalar("bool", "bool"),
            ty::Char => Form::Char,
            ty::Int(i) => match i {
                ty::IntTy::I8 => Form::Scalar("i8", "int8_t"),
                ty::IntTy::I16 => Form::Scalar("i16", "int16_t"),
                ty::IntTy::I32 => Form::Scalar("i32", "int32_t"),
                ty::IntTy::I64 => Form::Scalar("i64", "int64_t"),
                ty::IntTy::Isize => Form::Scalar("isize", "ptrdiff_t"),
                ty::IntTy::I128 => Form::Wide("i128"),
            },
            ty::Uint(i) => match i {
                ty::UintTy::U8 => Form::Scalar("u8", "uint8_t"),
                ty::UintTy::U16 => Form::Scalar("u16", "uint16_t"),
                ty::UintTy::U32 => Form::Scalar("u32", "uint32_t"),
                ty::UintTy::U64 => Form::Scalar("u64", "uint64_t"),
                ty::UintTy::Usize => Form::Scalar("usize", "size_t"),
                ty::UintTy::U128 => Form::Wide("u128"),
            },
            ty::Float(ty::FloatTy::F32) => Form::Float(32),
            ty::Float(ty::FloatTy::F64) => Form::Float(64),
            ty::Never => Form::Never,
            ty::Array(x, n) => {
                let len = n
                    .try_to_target_usize(self.tcx)
                    .ok_or_else(|| format!("the type `{t}`, whose length isn't known"))?;
                match self.form(*x)? {
                    of @ (Form::Scalar(..)
                    | Form::Char
                    | Form::Float(_)
                    | Form::Wide(_)
                    | Form::Array(..)
                    | Form::Mirror { .. }) => Form::Array(Box::new(of), len),
                    _ => return Err(format!("the type `{t}`")),
                }
            }
            ty::Tuple(xs) if xs.is_empty() => Form::Unit,
            ty::Tuple(xs) => Form::Tuple(xs.iter().map(|x| self.form(x)).collect::<Answer<_>>()?),
            ty::Ref(r, x, m) => match x.kind() {
                ty::Str if m.is_not() => Form::Text {
                    of: None,
                    key: self.key(*r),
                    exclusive: false,
                },
                // one that Rust lends for longer than a call has no form
                ty::Slice(e) if e.is_integral() && (m.is_not() || self.key(*r).is_none()) => {
                    match self.form(*e)? {
                        Form::Scalar(t, c) => Form::Text {
                            of: Some((t, c)),
                            key: self.key(*r),
                            exclusive: m.is_mut(),
                        },
                        _ => return Err(format!("the type `{t}`")),
                    }
                }
                _ if m.is_not() && (x.is_numeric() || x.is_bool() || x.is_char()) => {
                    Form::Copied(Box::new(self.form(*x)?))
                }
                ty::Array(..) if m.is_not() => Form::Copied(Box::new(self.form(*x)?)),
                ty::Adt(..) => match self.form(*x)? {
                    Form::Own {
                        name,
                        keys,
                        rust,
                        room,
                    } => Form::Lent {
                        name,
                        keys,
                        rust,
                        room,
                        key: self.key(*r),
                        exclusive: m.is_mut(),
                    },
                    // read through the reference, since nothing in it changes hands
                    mirror @ Form::Mirror { .. } if m.is_not() => Form::Copied(Box::new(mirror)),
                    _ => return Err(format!("the type `{t}`")),
                },
                _ => return Err(format!("the type `{t}`")),
            },
            ty::Adt(def, args) if self.tcx.is_diagnostic_item(sym::Option, def.did()) => {
                Form::Option(Box::new(self.form(args.type_at(0))?))
            }
            ty::Adt(def, args) if self.tcx.is_diagnostic_item(sym::Result, def.did()) => {
                Form::Result(
                    Box::new(self.form(args.type_at(0))?),
                    Box::new(self.form(args.type_at(1))?),
                )
            }
            ty::Adt(def, _)
                if !def.did().is_local()
                    && !self.tcx.visible_parent_map(()).contains_key(&def.did()) =>
            {
                return Err(format!(
                    "the type `{t}`, which its crate doesn't name in public"
                ));
            }
            ty::Adt(..) => {
                if let Some(mirror) = self.mirror(t) {
                    return Ok(mirror);
                }
                let mut keys = Vec::new();
                for r in t.walk().filter_map(|a| a.as_region()) {
                    keys.push(match self.key(r) {
                        Some(k) => k,
                        None => return Err(format!("the lifetime `{r}` in `{t}`")),
                    });
                }
                Form::Own {
                    name: self.name(t, None),
                    keys,
                    rust: self.rust(t),
                    room: self.room(t)?,
                }
            }
            _ => return Err(format!("the type `{t}`")),
        };
        // the core has no instance of a type for `!`
        if form != Form::Never && never(&form) {
            return Err(format!(
                "the type `{t}`, which Proverb can't take apart yet"
            ));
        }
        Ok(form)
    }

    /// The bytes that a value of a type takes.
    fn room(&self, t: Ty<'tcx>) -> Answer<Room> {
        let plain = self.plain(t);
        if !plain.is_sized(self.tcx, self.env()) {
            return Err(format!("the type `{t}`, which has no fixed size"));
        }
        let layout = self.tcx.layout_of(self.env().as_query_input(plain));
        let layout = layout.map_err(|_| format!("the type `{t}`, whose size isn't known"))?;
        let room = Room {
            size: layout.size.bytes(),
            align: layout.align.bytes(),
        };
        // C's conventions place a wider one in a way of their own
        if room.align > 16 {
            return Err(format!(
                "the type `{t}`, whose address is a multiple of {}",
                room.align
            ));
        }
        if room.size == 0 && plain.needs_drop(self.tcx, self.env()) {
            return Err(format!(
                "the type `{t}`, which has a destructor and no bytes"
            ));
        }
        Ok(room)
    }

    /// A type with nothing hidden and nothing to free is the same type in Proverb.
    fn mirror(&mut self, t: Ty<'tcx>) -> Option<Form> {
        let ty::Adt(def, args) = t.kind() else {
            return None;
        };
        if def.is_union()
            || t.walk().any(|a| a.as_region().is_some())
            || t.needs_drop(self.tcx, self.env())
        {
            return None;
        }
        // a program outside the crate can't write a private type or field
        let hidden =
            !def.did().is_local() && !self.tcx.visible_parent_map(()).contains_key(&def.did());
        if hidden || (!def.is_enum() && def.all_fields().any(|f| !f.vis.is_public())) {
            return None;
        }
        let mut variants = Vec::new();
        for v in def.variants() {
            if v.is_field_list_non_exhaustive() || (!def.is_enum() && v.fields.is_empty()) {
                return None;
            }
            let mut fields = Vec::new();
            for f in &v.fields {
                let x = f.ty(self.tcx, *args).skip_norm_wip();
                let plain = (x.is_integral()
                    && !matches!(
                        x.kind(),
                        ty::Int(ty::IntTy::I128) | ty::Uint(ty::UintTy::U128)
                    ))
                    || x.is_bool()
                    || x.is_floating_point()
                    || (x.is_adt() && x != t && self.mirror(x).is_some());
                if !plain {
                    return None;
                }
                fields.push((f.name.to_string(), self.form(x).ok()?));
            }
            let named = match v.ctor_kind() {
                Some(CtorKind::Const) => None,
                Some(CtorKind::Fn) => Some(false),
                None => Some(true),
            };
            variants.push(Variant {
                name: v.name.to_string(),
                named,
                fields,
            });
        }
        // one that a later version may extend is still read as it is now
        if variants.is_empty() || def.is_variant_list_non_exhaustive() {
            return None;
        }
        Some(Form::Mirror {
            name: self.name(t, None),
            rust: self.rust(t),
            variants,
            is_enum: def.is_enum(),
            copy: self.tcx.type_is_copy_modulo_regions(self.env(), t),
        })
    }

    fn env(&self) -> ty::TypingEnv<'tcx> {
        ty::TypingEnv::fully_monomorphized()
    }

    fn implements(&self, of: DefId, t: Ty<'tcx>) -> bool {
        let args = self
            .tcx
            .generics_of(of)
            .own_params
            .iter()
            .map(|_| GenericArg::from(t));
        let (infcx, env) = self.tcx.infer_ctxt().build_with_typing_env(self.env());
        infcx
            .type_implements_trait(of, args, env)
            .must_apply_modulo_regions()
    }

    fn calls(&self, name: &str) -> bool {
        if self.everything {
            return true;
        }
        self.used.called.contains(name)
    }

    fn members(&mut self, t: Ty<'tcx>) {
        // with its own lifetimes again
        let ty::Adt(def, plain) = t.kind() else {
            return;
        };
        let mut of = 0;
        let identity = ty::GenericArgs::identity_for_item(self.tcx, def.did());
        // also those further in, as in `DelayedFormat<StrftimeItems<'a>>`
        let mut inside = 1000;
        let args = self
            .tcx
            .mk_args_from_iter(plain.iter().zip(identity).map(|(p, i)| {
                match p.as_type() {
                    Some(x) => ty::fold_regions(self.tcx, x, |_, _| {
                        inside += 1;
                        ty::Region::new_early_param(
                            self.tcx,
                            ty::EarlyParamRegion {
                                index: inside,
                                name: Symbol::intern(&format!("'i{inside}")),
                            },
                        )
                    })
                    .into(),
                    None if p.as_region().is_some() => i,
                    None => p,
                }
            }));
        let t = Ty::new_adt(self.tcx, *def, args);
        self.keys.clear();
        for r in t.walk().filter_map(|a| a.as_region()) {
            of += 1;
            self.keys.push((r, letter(of)));
        }
        let own_keys = self.keys.clone();
        let is_mirror = self.mirror(t);
        let name = self.name(t, None);
        let mut functions = Vec::new();
        for imp in self.tcx.inherent_impls(def.did()).to_vec() {
            let of = self.tcx.type_of(imp).instantiate_identity().skip_norm_wip();
            let mut to = HashMap::new();
            if !same(of, t, &mut to) {
                continue;
            }
            for m in self.tcx.associated_item_def_ids(imp).to_vec() {
                let name = self.tcx.item_name(m);
                let public = self.tcx.visibility(m).is_public();
                if self.tcx.def_kind(m) != DefKind::AssocFn || !public || !self.asked(name.as_str())
                {
                    continue;
                }
                if self
                    .tcx
                    .lookup_stability(m)
                    .is_some_and(|s| s.is_unstable())
                {
                    continue;
                }
                let around = ty::GenericArgs::identity_for_item(self.tcx, imp);
                let around = self
                    .tcx
                    .mk_args_from_iter(around.iter().map(|a| *to.get(&a).unwrap_or(&a)));
                self.keys = own_keys.clone();
                functions.extend(self.function(m, around, name.as_str(), Some(t)));
            }
        }
        // what the traits give that the program names, as `use` does in Rust
        let usual = self
            .tcx
            .get_diagnostic_item(sym::Default)
            .filter(|_| self.calls("default"));
        for of in self.traits.clone().into_iter().chain(usual) {
            // `Mul` is `Mul<Self>` unless something else is written
            let tcx = self.tcx;
            let own = &tcx.generics_of(of).own_params;
            if own.iter().skip(1).any(|p| p.default_value(tcx).is_none()) {
                continue;
            }
            let whole = |t: Ty<'tcx>| {
                ty::GenericArgs::for_item(tcx, of, |p, before| match p.default_value(tcx) {
                    Some(d) if p.index > 0 => d.instantiate(tcx, before).skip_norm_wip(),
                    _ => t.into(),
                })
            };
            let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(self.env());
            if !infcx
                .type_implements_trait(of, whole(self.plain(t)), env)
                .must_apply_modulo_regions()
            {
                continue;
            }
            for m in self.tcx.associated_item_def_ids(of).to_vec() {
                let name = self.tcx.item_name(m);
                if self.tcx.def_kind(m) != DefKind::AssocFn
                    || !self.asked(name.as_str())
                    || functions.iter().any(|f: &Function| f.name == name.as_str())
                {
                    continue;
                }
                self.keys = own_keys.clone();
                let around = whole(t);
                functions.extend(self.function(m, around, name.as_str(), Some(t)));
            }
        }
        // what traits of `std` give, by the methods' usual names
        for (method, of) in [
            ("clone", sym::Clone),
            ("to_string", sym::Display),
            ("next", sym::Iterator),
            ("eq", sym::PartialEq),
            ("text", sym::Deref),
            // a future with a name, such as `JoinHandle<T>`
            ("wait", sym::future_trait),
        ] {
            if !self.calls(method) || functions.iter().any(|f: &Function| f.name == method) {
                continue;
            }
            self.keys = own_keys.clone();
            if let Some(f) = self.usual(t, method, of) {
                functions.push(f);
            }
        }
        if let Some(form) = is_mirror {
            let copy = self.tcx.type_is_copy_modulo_regions(self.env(), t);
            self.facts.mirrors.push((form, functions, copy));
            return;
        }
        // its form says why, where a function uses it
        let Ok(room) = self.room(t) else {
            return;
        };
        let whole = self.plain(t);
        let crosses = |x: Symbol| {
            self.tcx
                .get_diagnostic_item(x)
                .is_some_and(|x| self.implements(x, whole))
        };
        let sync = self
            .tcx
            .lang_items()
            .sync_trait()
            .is_some_and(|x| self.implements(x, whole));
        self.facts.handles.push(Handle {
            name,
            rust: self.rust(t),
            keys: own_keys.iter().map(|(_, k)| k.clone()).collect(),
            send: crosses(sym::Send) && sync,
            enters: self.in_tokio(self.tcx.crate_name(def.did().krate).as_str()),
            drops: whole.needs_drop(self.tcx, self.env()),
            room,
            functions,
        });
    }

    /// Whether borrowed text will do, or only text that lives forever, as with
    /// `impl From<&'static str> for Id`.
    fn for_any_lifetime(&self, of: DefId, args: GenericArgs<'tcx>) -> bool {
        let tcx = self.tcx;
        let any = ty::Region::new_early_param(
            tcx,
            ty::EarlyParamRegion {
                index: 0,
                name: Symbol::intern("'any"),
            },
        );
        let args = ty::fold_regions(tcx, args, |r, _| if r.is_erased() { any } else { r });
        let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(self.env());
        let ocx = rustc_trait_selection::traits::ObligationCtxt::new(&infcx);
        let cause = rustc_middle::traits::ObligationCause::dummy();
        ocx.register_obligation(rustc_infer::traits::Obligation::new(
            tcx,
            cause,
            env,
            ty::TraitRef::new_from_args(tcx, of, args),
        ));
        matches!(
            ocx.evaluate_obligations_error_on_ambiguity(),
            rustc_infer::traits::TraitErrors::NoErrors
        ) && ocx
            .resolve_regions(rustc_hir::def_id::CRATE_DEF_ID, env, [])
            .is_empty()
    }

    /// Called by the program, or by a name with the type of an instance added.
    fn asked(&self, name: &str) -> bool {
        self.calls(name)
            || self.used.called.iter().any(|c| {
                c.strip_prefix(name)
                    .is_some_and(|rest| rest.starts_with('_'))
            })
    }

    fn usual(&mut self, t: Ty<'tcx>, method: &str, of: Symbol) -> Option<Function> {
        let id = match of {
            sym::Iterator => self.tcx.get_diagnostic_item(sym::Iterator),
            sym::PartialEq => self.tcx.lang_items().eq_trait(),
            sym::Deref => self.tcx.lang_items().deref_trait(),
            sym::future_trait => self.tcx.lang_items().future_trait(),
            of => self.tcx.get_diagnostic_item(of),
        }?;
        if !self.implements(id, self.plain(t)) {
            return None;
        }
        let rust = self.rust(t);
        let me = self.form(t).ok()?;
        let (mode, lent) = if method == "next" {
            ("&mut", true)
        } else {
            ("&", false)
        };
        let this = |me: &Form| match me.clone() {
            Form::Own {
                name,
                keys,
                rust,
                room,
            } => Form::Lent {
                name,
                keys,
                rust,
                room,
                key: None,
                exclusive: lent,
            },
            other => other,
        };
        let mut args = vec![Arg::Plain(Param {
            name: "self".into(),
            form: this(&me),
            mode,
        })];
        let tcx = self.tcx;
        if method == "wait" {
            let out = self.associated(id, t)?;
            let out = tcx
                .try_normalize_erasing_regions(self.env(), ty::Unnormalized::new(out))
                .unwrap_or(out);
            let ret = match self.form(out) {
                Ok(x) => x,
                Err(e) => {
                    self.facts
                        .left_out
                        .push(format!("{}::wait: {e}", self.short(t)));
                    return None;
                }
            };
            let path = "std::convert::identity".to_string();
            let check = self.check(&[t], out, &path, method, &HashMap::new(), true);
            let args = vec![Arg::Plain(Param {
                name: "self".into(),
                form: me,
                mode: "",
            })];
            let needs = Some((vec!["Rust".into(), "Suspend".into()], String::new()));
            return Some(Function {
                again: false,
                enters: false,
                waits: true,
                name: method.into(),
                rust: path,
                args,
                ret,
                method: true,
                check,
                needs,
            });
        }
        let (path, ret, out) = match method {
            "clone" => (format!("<{rust} as Clone>::clone"), me.clone(), t),
            "to_string" => {
                let string = self
                    .tcx
                    .type_of(self.tcx.lang_items().string()?)
                    .instantiate_identity()
                    .skip_norm_wip();
                (
                    format!("<{rust} as ToString>::to_string"),
                    self.form(string).ok()?,
                    string,
                )
            }
            "eq" => {
                args.push(Arg::Plain(Param {
                    name: "other".into(),
                    form: this(&me),
                    mode,
                }));
                (
                    format!("<{rust} as PartialEq>::eq"),
                    Form::Scalar("bool", "bool"),
                    tcx.types.bool,
                )
            }
            "next" => {
                let item = self.associated(id, t)?;
                let some = Ty::new_option(tcx, item);
                let item = match self.form(item) {
                    Ok(x) => x,
                    Err(e) => {
                        self.facts
                            .left_out
                            .push(format!("{}::next: {e}", self.short(t)));
                        return None;
                    }
                };
                (
                    format!("<{rust} as Iterator>::next"),
                    Form::Option(Box::new(item)),
                    some,
                )
            }
            _ => {
                if self.associated(id, t)? != self.tcx.types.str_ {
                    return None;
                }
                (
                    format!("<{rust} as std::ops::Deref>::deref"),
                    Form::Text {
                        of: None,
                        key: None,
                        exclusive: false,
                    },
                    Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.str_),
                )
            }
        };
        let by = if lent {
            Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, t)
        } else {
            Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t)
        };
        let check = self.check(
            &vec![by; args.len()],
            out,
            &path,
            method,
            &HashMap::new(),
            false,
        );
        Some(Function {
            again: false,
            enters: false,
            waits: false,
            name: method.into(),
            rust: path,
            args,
            ret,
            method: true,
            check,
            needs: None,
        })
    }

    /// The one associated type of an implementation, for these lifetimes.
    fn associated(&self, of: DefId, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let item = self
            .tcx
            .associated_item_def_ids(of)
            .iter()
            .copied()
            .find(|m| self.tcx.def_kind(*m) == DefKind::AssocTy)?;
        for imp in self.tcx.all_impls(of) {
            let header = self
                .tcx
                .impl_trait_header(imp)
                .trait_ref
                .instantiate_identity()
                .skip_norm_wip();
            let mut to = HashMap::new();
            if !same(header.self_ty(), t, &mut to)
                || matches!(header.self_ty().kind(), ty::Param(_))
            {
                continue;
            }
            let args = ty::GenericArgs::identity_for_item(self.tcx, imp);
            let args = self
                .tcx
                .mk_args_from_iter(args.iter().map(|a| *to.get(&a).unwrap_or(&a)));
            let found = self
                .tcx
                .associated_items(imp)
                .in_definition_order()
                .find(|a| a.trait_item_def_id() == Some(item))?;
            let found = self
                .tcx
                .type_of(found.def_id)
                .instantiate(self.tcx, args)
                .skip_norm_wip();
            return (!found.has_non_region_param() && !found.has_aliases()).then_some(found);
        }
        None
    }

    /// The instances of a function that can cross: one, unless a type parameter
    /// leaves a choice. Then the first has the function's name, and the others
    /// have the type added.
    fn function(
        &mut self,
        id: DefId,
        around: GenericArgs<'tcx>,
        name: &str,
        on: Option<Ty<'tcx>>,
    ) -> Vec<Function> {
        let label = on.map_or(name.to_string(), |t| format!("{}::{name}", self.short(t)));
        let before = self.keys.clone();
        match self.instances(id, around, name, on) {
            Ok(found) => found,
            Err(e) => {
                self.keys = before;
                if self.is_async(id) {
                    self.facts.left_out_async.insert(format!("{label}: {e}"));
                }
                self.facts.left_out.push(format!("{label}: {e}"));
                vec![]
            }
        }
    }

    fn instances(
        &mut self,
        id: DefId,
        around: GenericArgs<'tcx>,
        name: &str,
        on: Option<Ty<'tcx>>,
    ) -> Answer<Vec<Function>> {
        let tcx = self.tcx;
        let mut choices: Vec<(ty::GenericParamDef, Vec<Ty<'tcx>>)> = Vec::new();
        let mut callbacks = HashMap::new();
        let whole = ty::GenericArgs::for_item(tcx, id, |p, _| {
            around
                .get(p.index as usize)
                .unwrap_or_else(|| tcx.mk_param_from_def(p))
        });
        for p in &tcx.generics_of(id).own_params {
            match p.kind {
                ty::GenericParamDefKind::Lifetime => continue,
                ty::GenericParamDefKind::Const { .. } => return Err("a const parameter".into()),
                ty::GenericParamDefKind::Type { .. } => {}
            }
            let bounds: Vec<_> = tcx
                .clauses_of(id)
                .instantiate(tcx, whole)
                .into_iter()
                .map(|(c, _)| c.skip_norm_wip())
                .filter(|c| match c.kind().skip_binder() {
                    // also `K: Borrow<Q>`, which decides `Q`
                    ty::ClauseKind::Trait(t) => t.trait_ref.args.types().any(|x| {
                        x.walk()
                            .any(|y| y.as_type().is_some_and(|y| y.is_param(p.index)))
                    }),
                    ty::ClauseKind::Projection(t) => t.projection_term.self_ty().is_param(p.index),
                    _ => false,
                })
                .collect();
            if let Some(call) = self.closure(&bounds)? {
                let me = Ty::new_param(tcx, p.index, p.name);
                let keeps = tcx
                    .clauses_of(id)
                    .instantiate(tcx, whole)
                    .into_iter()
                    .any(|(c, _)| match c.skip_norm_wip().kind().skip_binder() {
                        ty::ClauseKind::TypeOutlives(o) => o.0 == me,
                        ty::ClauseKind::Trait(t) => {
                            t.self_ty() == me && tcx.trait_is_auto(t.def_id())
                        }
                        _ => false,
                    });
                if keeps {
                    return Err("a closure that Rust may keep or give to another thread".into());
                }
                callbacks.insert(p.index, call);
                continue;
            }
            // text that lives for the call. `'static` would let Rust keep it
            let strings = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.str_);
            let me = Ty::new_param(tcx, p.index, p.name);
            let kept = tcx
                .clauses_of(id)
                .instantiate(tcx, whole)
                .into_iter()
                .any(|(c, _)| match c.skip_norm_wip().kind().skip_binder() {
                    ty::ClauseKind::TypeOutlives(o) => o.0 == me,
                    ty::ClauseKind::Trait(t) => {
                        t.trait_ref.args.types().any(|x| x == me)
                            && free(t.trait_ref.args).next().is_some()
                    }
                    _ => false,
                });
            let string = tcx
                .type_of(tcx.lang_items().string().unwrap())
                .instantiate_identity()
                .skip_norm_wip();
            let c = &tcx.types;
            let bytes = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, Ty::new_slice(tcx, c.u8));
            let some = [
                c.str_, strings, bytes, c.usize, c.u32, c.i32, c.u64, c.i64, c.f64, c.bool, string,
            ];
            // `impl Into<Arg>` takes an `Arg`
            let itself = bounds.iter().filter_map(|b| match b.kind().skip_binder() {
                ty::ClauseKind::Trait(of) if tcx.is_diagnostic_item(sym::Into, of.def_id()) => {
                    of.trait_ref.args.get(1)?.as_type()
                }
                _ => None,
            });
            let itself: Vec<_> = itself
                .filter(|t| !t.has_non_region_param() && !some.contains(t))
                .collect();
            let fits = |t: &Ty<'tcx>| {
                bounds.iter().all(|b| match b.kind().skip_binder() {
                    ty::ClauseKind::Trait(of) => {
                        let args =
                            tcx.mk_args_from_iter(of.trait_ref.args.iter().map(
                                |a| match a.as_type() {
                                    Some(x) => put(tcx, x, p.index, *t).into(),
                                    None => a,
                                },
                            ));
                        let args = tcx.erase_and_anonymize_regions(args);
                        let (infcx, env) = tcx
                            .infer_ctxt()
                            .build_with_typing_env(ty::TypingEnv::fully_monomorphized());
                        !args.has_non_region_param()
                            && infcx
                                .type_implements_trait(of.def_id(), args, env)
                                .must_apply_modulo_regions()
                            && (!t.is_ref() || self.for_any_lifetime(of.def_id(), args))
                    }
                    // `Item = char` of an iterator, say, which bytes don't have
                    ty::ClauseKind::Projection(_) => *t != bytes,
                    _ => true,
                })
            };
            let fit: Vec<_> = some
                .into_iter()
                .chain(itself)
                .filter(|t| !(kept && t.is_ref()))
                .filter(fits)
                .collect();
            if fit.is_empty() || bounds.len() < 2 {
                return Err(format!(
                    "the type parameter `{}`, which nothing here decides",
                    p.name
                ));
            }
            choices.push((p.clone(), fit));
        }
        if choices.len() > 1 {
            return Err("more than one type parameter".into());
        }
        let Some((p, fit)) = choices.pop() else {
            return Ok(vec![self.instance(id, whole, name, on, callbacks)?]);
        };
        let mut out = Vec::new();
        let before = self.keys.clone();
        let mut why = None;
        // The first that crosses has the function's name.
        let mut plain = false;
        for t in fit {
            let shown = if t.builtin_deref(true).is_some_and(|x| x.is_slice()) {
                "bytes".into()
            } else if t.is_ref() || t.is_str() {
                "str".into()
            } else {
                self.short(t)
            };
            let first = !plain;
            let name = if first {
                name.to_string()
            } else {
                format!("{name}_{shown}")
            };
            // `random::<bool>` can't be `random_bool`, which `Rng` has already
            let other = tcx.opt_parent(id).filter(|p| {
                !first && matches!(tcx.def_kind(*p), DefKind::Trait | DefKind::Impl { .. })
            });
            let taken = other.is_some_and(|p| {
                tcx.associated_item_def_ids(p)
                    .iter()
                    .any(|m| tcx.opt_item_name(*m).is_some_and(|n| n.as_str() == name))
            });
            if taken || (!first && !self.calls(&name)) {
                continue;
            }
            let args = tcx.mk_args_from_iter(whole.iter().map(|a| {
                if a.as_type().is_some_and(|x| x.is_param(p.index)) {
                    t.into()
                } else {
                    a
                }
            }));
            self.keys = before.clone();
            match self.instance(id, args, &name, on, HashMap::new()) {
                Ok(one) => {
                    plain = true;
                    if self.calls(&name) {
                        out.push(Function {
                            again: !out.is_empty(),
                            ..one
                        });
                    }
                }
                Err(e) => why = why.or(Some(e)),
            }
        }
        match why {
            Some(why) if !plain => Err(why),
            _ => Ok(out),
        }
    }

    fn instance(
        &mut self,
        id: DefId,
        args: GenericArgs<'tcx>,
        name: &str,
        on: Option<Ty<'tcx>>,
        mut callbacks: HashMap<u32, (bool, Vec<Ty<'tcx>>, Ty<'tcx>)>,
    ) -> Answer<Function> {
        let tcx = self.tcx;
        let sig = tcx
            .liberate_late_bound_regions(id, tcx.fn_sig(id).instantiate(tcx, args).skip_norm_wip());
        // before the next step, which looks through `impl Future`
        let awaited = self.awaited(sig.output());
        // `<Utc as TimeZone>::Offset` is a type that rustc can name
        let mut named = ty::BottomUpFolder {
            tcx,
            ty_op: |t| match t.kind() {
                ty::Alias(..)
                    if free(t).next().is_none()
                        && !t.has_non_region_param()
                        && !t.has_escaping_bound_vars() =>
                {
                    tcx.try_normalize_erasing_regions(
                        ty::TypingEnv::fully_monomorphized(),
                        ty::Unnormalized::new(t),
                    )
                    .unwrap_or(t)
                }
                _ => t,
            },
            lt_op: |r| r,
            ct_op: |c| c,
        };
        let sig = sig.fold_with(&mut named);
        let awaited = awaited.map(|t| t.fold_with(&mut named));
        if sig.safety().is_unsafe() {
            return Err("`unsafe`, which needs a contract written by hand".into());
        }
        // A lifetime is a key if a value has it. Otherwise it is a borrow for the call.
        let output = awaited.unwrap_or(sig.output());
        let place = match output.kind() {
            ty::Ref(r, x, _) if x.is_str() || matches!(x.kind(), ty::Slice(_)) => Some(*r),
            _ => None,
        };
        let mut values = Vec::new();
        for t in sig.inputs() {
            let inside = if let ty::Ref(_, x, _) = t.kind() {
                *x
            } else {
                *t
            };
            // an implementation from the program is borrowed for the call
            if matches!(inside.kind(), ty::Dynamic(..)) {
                continue;
            }
            values.extend(inside.walk().filter_map(|a| a.as_region()));
        }
        let mut lenders = 0;
        for t in sig.inputs() {
            lenders += usize::from(matches!(t.kind(), ty::Ref(r, ..) if place == Some(*r)));
        }
        let by_place = place.is_some_and(|r| {
            !values.contains(&r) && (lenders == 1 || r.is_static()) && self.key(r).is_none()
        });
        if !by_place {
            // a number behind a reference is copied, so its lifetime is not needed
            let output = output.fold_with(&mut ty::BottomUpFolder {
                tcx,
                ty_op: |t| match t.kind() {
                    ty::Ref(_, x, m) if m.is_not() && copied(*x) => *x,
                    _ => t,
                },
                lt_op: |r| r,
                ct_op: |c| c,
            });
            values.extend(output.walk().filter_map(|a| a.as_region()));
        }
        // `V: Extend<&'a u32>` keeps what it is given, though no value has `'a`
        for (clause, _) in tcx.clauses_of(id).instantiate(tcx, args) {
            values
                .extend(free(clause.skip_norm_wip()).filter(|r| !r.is_erased() && !r.is_static()));
        }
        for t in sig.inputs() {
            if let ty::Ref(r, ..) = t.kind()
                && r.is_static()
            {
                return Err("a parameter that is borrowed for `'static`".into());
            }
        }
        for r in values {
            if self.key(r).is_none() {
                if r.is_erased() {
                    return Err("a result that keeps the text it was given".into());
                }
                if r.is_static() {
                    return Err("`'static` in a value".into());
                }
                let name = letter(self.keys.len() + 1);
                self.keys.push((r, name));
            }
        }
        for clause in tcx.clauses_of(id).instantiate(tcx, args) {
            if matches!(
                clause.0.skip_norm_wip().kind().skip_binder(),
                ty::ClauseKind::RegionOutlives(_)
            ) {
                return Err("a lifetime that has to outlive another".into());
            }
        }
        // rustc believes what the types of a signature imply, as `'b: 'a` for
        // `&'a X<'b>`, and Proverb code doesn't have to show it. A value that is
        // passed does show it, since nothing makes one without. `None` doesn't.
        let mut implied = vec![];
        let mut shown = vec![];
        for t in sig.inputs().iter().copied().chain([output]) {
            self.outlives(t, &mut implied);
        }
        for t in sig.inputs() {
            let value = t.builtin_deref(true).unwrap_or(*t);
            if value.ty_adt_def().is_some() && matches!(self.form(value)?, Form::Own { .. }) {
                self.outlives(*t, &mut shown);
            }
        }
        for (long, short) in implied {
            if self.key(short).is_some() && !long.is_static() && !reaches(&shown, long, short) {
                return Err(
                    "a lifetime that has to outlive another, which no parameter shows".into(),
                );
            }
        }
        let method = tcx.opt_associated_item(id).is_some_and(|a| a.is_method());
        let names = tcx.fn_arg_idents(id);
        let closures = callbacks.clone();
        let mut out = Vec::new();
        for (i, t) in sig.inputs().iter().enumerate() {
            let name = names
                .get(i)
                .copied()
                .flatten()
                .map_or(format!("p{i}"), |n| n.to_string());
            let name = if i == 0 && method {
                "self".to_string()
            } else {
                clean(&name)
            };
            if let ty::Param(p) = t.kind() {
                let (exclusive, inputs, ret) =
                    callbacks.remove(&p.index).ok_or("a type parameter")?;
                let of = format!(
                    "{}Call",
                    camel(&format!(
                        "{}_{}",
                        on.map_or(String::new(), |t| self.short(t)),
                        tcx.item_name(id)
                    ))
                );
                let call = Method {
                    name: "call".into(),
                    exclusive,
                    params: self.given(&inputs)?,
                    ret: self.returned(ret)?,
                };
                out.push(Arg::Call(Callback {
                    param: name,
                    of,
                    methods: vec![call],
                    rust_trait: None,
                    exclusive,
                }));
                continue;
            }
            if let ty::Ref(r, x, m) = t.kind()
                && let ty::Dynamic(bounds, ..) = x.kind()
            {
                if self.key(*r).is_some() {
                    return Err("an implementation of a trait that Rust may keep".into());
                }
                let of = bounds.principal_def_id().ok_or("a `dyn` without a trait")?;
                let methods = self.trait_methods(of)?;
                let by = if m.is_mut() { "&mut " } else { "&" };
                let path = crate::named!(tcx.def_path_str(of));
                out.push(Arg::Call(Callback {
                    param: name,
                    of: tcx.item_name(of).to_string(),
                    methods,
                    rust_trait: Some((path, by)),
                    exclusive: m.is_mut(),
                }));
                continue;
            }
            let form = match self.form(*t)? {
                Form::Copied(x) if matches!(*x, Form::Mirror { .. } | Form::Array(..)) => *x,
                form => form,
            };
            if let ty::Ref(r, ..) = t.kind()
                && matches!(
                    form,
                    Form::Copied(_) | Form::Mirror { .. } | Form::Array(..)
                )
                && (self.key(*r).is_some() || by_place && place == Some(*r))
            {
                return Err("a borrow that Rust may keep of a value that is copied".into());
            }
            let mode =
                match t.kind() {
                    ty::Ref(..) if matches!(form, Form::Copied(_)) => "",
                    ty::Ref(r, _, m)
                        if self.key(*r).is_none()
                            || matches!(form, Form::Mirror { .. } | Form::Array(..)) =>
                    {
                        if m.is_mut() { "&mut" } else { "&" }
                    }
                    _ => "",
                };
            if never(&form) {
                return Err(format!("the parameter `{t}`, which no value can fill"));
            }
            if mode.is_empty() && !t.is_ref() && needs_value(&form) {
                return Err(format!("the parameter `{t}`"));
            }
            out.push(Arg::Plain(Param { name, form, mode }));
        }
        let ret = self.form(output)?;
        // its elements can't be copied out of it in Rust
        let lent = output
            .walk()
            .filter_map(|a| a.as_type())
            .find(|t| matches!(t.kind(), ty::Ref(_, x, _) if x.is_array() && !copied(*x)));
        if let Some(t) = lent {
            return Err(format!("the type `{t}`"));
        }
        let path = crate::named!(tcx.def_path_str(id));
        let own: Vec<_> = tcx
            .generics_of(id)
            .own_params
            .iter()
            .filter(|p| {
                !matches!(
                    p.kind,
                    ty::GenericParamDefKind::Lifetime
                        | ty::GenericParamDefKind::Type {
                            synthetic: true,
                            ..
                        }
                )
            })
            .map(|p| {
                args[p.index as usize].as_type().map_or("_".into(), |t| {
                    if t.has_non_region_param() {
                        "_".to_string()
                    } else {
                        self.rust(t)
                    }
                })
            })
            .collect();
        let own = if own.is_empty() || own.iter().any(|x| x == "_") {
            String::new()
        } else {
            format!("::<{}>", own.join(", "))
        };
        let rust = match on {
            Some(t) => {
                let of = tcx.trait_of_assoc(id).map_or(String::new(), |of| {
                    format!(" as {}", crate::named!(tcx.def_path_str(of)))
                });
                format!("<{}{of}>::{}{own}", self.rust(t), tcx.item_ident(id))
            }
            None => format!("{path}{own}"),
        };
        let check = self.check(
            sig.inputs(),
            output,
            &rust,
            tcx.item_name(id).as_str(),
            &closures,
            awaited.is_some(),
        );
        // what waits needs the right to wait, whatever else it says
        let mut needs = self.needs(id);
        if let Some((roots, why)) = &needs
            && why.is_empty()
            && !roots.iter().any(|r| r == "Rust")
        {
            return Err("`#[proverb::needs(..)]` without `Rust` and without a reason".into());
        }
        if awaited.is_none()
            && let Some((roots, _)) = &needs
            && roots.iter().any(|r| r == "Suspend")
        {
            let send = tcx.get_diagnostic_item(sym::Send);
            let stays = sig
                .inputs()
                .iter()
                .chain([&output])
                .find(|t| !send.is_some_and(|send| self.implements(send, self.plain(**t))));
            if let Some(t) = stays {
                return Err(format!(
                    "`Suspend`, for which the call may run on another thread, with `{t}`, which isn't `Send`"
                ));
            }
        }
        if awaited.is_some() {
            let (roots, _) = needs.get_or_insert_with(|| (vec!["Rust".into()], String::new()));
            if !roots.iter().any(|r| r == "Suspend") {
                roots.push("Suspend".into());
            }
        }
        if let Some((roots, _)) = &needs
            && !roots.iter().any(|r| r == "Rust")
        {
            if out.iter().any(|a| matches!(a, Arg::Call(_))) {
                self.facts.wrong.push(format!("\t`{path}` takes a callback, which may use all of `Rust`, so it can't need less"));
            }
            if boxed(&ret)
                && !(roots.iter().any(|r| r == "Heap") && roots.iter().any(|r| r == "Abort"))
            {
                self.facts.wrong.push(format!("\t`{path}` returns a value that Proverb keeps on Rust's heap, so it needs `Heap` and `Abort` too"));
            }
        }
        let enters = self.in_tokio(tcx.crate_name(id.krate).as_str());
        Ok(Function {
            again: false,
            enters,
            waits: awaited.is_some(),
            name: clean(name),
            rust,
            args: out,
            ret,
            method,
            check,
            needs,
        })
    }

    /// What `.await` gives, if a function returns a future: an `async fn`, an
    /// `impl Future`, or a boxed one.
    fn awaited(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let tcx = self.tcx;
        let gives = tcx.lang_items().future_output()?;
        match t.kind() {
            ty::Alias(..) => {
                let (of, args) = opaque(tcx, t)?;
                tcx.explicit_item_bounds(of)
                    .iter_instantiated_copied(tcx, args)
                    .find_map(|b| {
                        let p = b.skip_norm_wip().0.as_projection_clause()?.skip_binder();
                        (p.def_id() == gives).then(|| p.term.expect_type())
                    })
            }
            ty::Adt(_, args)
                if t.is_box() || tcx.lang_items().pin_type() == t.ty_adt_def().map(|d| d.did()) =>
            {
                let inside = args.type_at(0);
                match inside.kind() {
                    ty::Dynamic(bounds, ..) => bounds.projection_bounds().find_map(|p| {
                        let p = p.skip_binder();
                        (p.def_id == gives).then(|| p.term.expect_type())
                    }),
                    _ => self.awaited(inside),
                }
            }
            // `AsyncReadExt::read_u8` gives a future of a type that nobody can name
            ty::Adt(def, _)
                if !def.did().is_local()
                    && !tcx.visible_parent_map(()).contains_key(&def.did()) =>
            {
                let future = tcx.lang_items().future_trait()?;
                if self.implements(future, self.plain(t)) {
                    self.associated(future, t)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Whether a function returns a future, before anything is known of its type parameters.
    fn is_async(&self, id: DefId) -> bool {
        let t = self
            .tcx
            .fn_sig(id)
            .instantiate_identity()
            .skip_norm_wip()
            .skip_binder()
            .output();
        let Some(future) = self.tcx.lang_items().future_trait() else {
            return false;
        };
        self.awaited(t).is_some()
            || t.ty_adt_def().is_some_and(|d| {
                self.tcx.all_impls(future).any(|i| {
                    self.tcx
                        .impl_trait_header(i)
                        .trait_ref
                        .instantiate_identity()
                        .skip_norm_wip()
                        .self_ty()
                        .ty_adt_def()
                        == Some(d)
                })
            }) && !t.is_box()
    }

    /// What `#[proverb::needs(..)]` left in the function's documentation.
    #[allow(deprecated)]
    fn needs(&self, id: DefId) -> Option<(Vec<String>, String)> {
        self.tcx
            .get_all_attrs(id)
            .iter()
            .filter_map(|a| a.doc_str_and_fragment_kind().map(|d| d.0))
            .find_map(|d| {
                let (roots, why) = d
                    .as_str()
                    .strip_prefix("Proverb: needs(")?
                    .split_once(')')?;
                let roots = roots
                    .split(", ")
                    .filter(|r| !r.is_empty())
                    .map(String::from)
                    .collect();
                Some((
                    roots,
                    why.strip_prefix(" because ").unwrap_or("").to_string(),
                ))
            })
    }

    /// A method of a trait has the permissions that the trait gives it.
    fn needs_on_traits(&mut self) {
        for id in self.tcx.hir_body_owners().map(|d| d.to_def_id()) {
            if self.tcx.def_kind(id) == DefKind::AssocFn
                && self.tcx.trait_item_of(id).is_some()
                && self.needs(id).is_some()
            {
                let path = self.tcx.def_path_str(id);
                self.facts.wrong.push(format!(
                    "\t`{path}` belongs to a trait. `#[proverb::needs(..)]` is for other functions"
                ));
            }
        }
    }

    /// What Proverb is told about lifetimes, as a function in safe Rust that
    /// makes the same call. It is never called: rustc accepts it only if what
    /// Proverb is told is true. A borrow for the call has a lifetime of its own.
    fn check(
        &self,
        inputs: &[Ty<'tcx>],
        output: Ty<'tcx>,
        rust: &str,
        name: &str,
        closures: &HashMap<u32, (bool, Vec<Ty<'tcx>>, Ty<'tcx>)>,
        waits: bool,
    ) -> String {
        let tcx = self.tcx;
        let returned: Vec<_> = free(output).collect();
        let mut names: Vec<String> = Vec::new();
        let mut write = |t: Ty<'tcx>| {
            let t = t.fold_with(&mut ty::BottomUpFolder {
                tcx,
                ty_op: |t| t,
                lt_op: |r| {
                    if r.is_bound() {
                        return r;
                    }
                    let name: String = match (self.key(r), returned.iter().position(|x| *x == r)) {
                        (Some(k), _) => format!("'{k}"),
                        (_, Some(i)) => format!("'c{i}"),
                        _ => format!("'e{}", names.len()),
                    };
                    if !names.contains(&name) {
                        names.push(name.clone());
                    }
                    let index = names.iter().position(|n| *n == name).unwrap() as u32;
                    ty::Region::new_early_param(
                        tcx,
                        ty::EarlyParamRegion {
                            index,
                            name: Symbol::intern(&name),
                        },
                    )
                },
                ct_op: |c| c,
            });
            crate::named!(t.to_string())
        };
        let mut params = Vec::new();
        for (i, t) in inputs.iter().enumerate() {
            let of = match t.kind() {
                ty::Param(p) if let Some((exclusive, xs, ret)) = closures.get(&p.index) => {
                    let xs: Vec<_> = xs
                        .iter()
                        .map(|x| crate::named!(x.to_string()).replace("'_ ", ""))
                        .collect();
                    let by = if *exclusive {
                        "&mut dyn FnMut"
                    } else {
                        "&dyn Fn"
                    };
                    format!(
                        "{by}({}) -> {}",
                        xs.join(", "),
                        crate::named!(ret.to_string())
                    )
                }
                _ => write(*t),
            };
            params.push(format!("a{i}: {of}"));
        }
        let ret = write(output);
        let given: Vec<_> = (0..inputs.len()).map(|i| format!("a{i}")).collect();
        let call = rust.replace("'static", "'_");
        let (start, end) = if waits {
            ("async ", ".await")
        } else {
            ("", "")
        };
        format!(
            "{start}fn check_{}<{}>({}) -> {ret} {{ {call}({}){end} }}",
            name,
            names.join(", "),
            params.join(", "),
            given.join(", ")
        )
    }

    /// `FnMut(&A) -> B`: whether it may change what it captures, `A`s and `B`.
    fn closure(
        &self,
        bounds: &[ty::Clause<'tcx>],
    ) -> Answer<Option<(bool, Vec<Ty<'tcx>>, Ty<'tcx>)>> {
        let lang = self.tcx.lang_items();
        let mut found = None;
        let mut ret = self.tcx.types.unit;
        for b in bounds {
            match b.kind().skip_binder() {
                ty::ClauseKind::Trait(p) if self.tcx.is_fn_trait(p.def_id()) => {
                    let ty::Tuple(xs) = p.trait_ref.args.type_at(1).kind() else {
                        continue;
                    };
                    found = Some((Some(p.def_id()) != lang.fn_trait(), xs.to_vec()));
                }
                ty::ClauseKind::Projection(p) if Some(p.def_id()) == lang.fn_once_output() => {
                    ret = p.term.expect_type()
                }
                _ => {}
            }
        }
        Ok(found.map(|(m, xs)| (m, xs, ret)))
    }

    /// What Rust gives a callback.
    fn given(&mut self, inputs: &[Ty<'tcx>]) -> Answer<Vec<Param>> {
        let mut out = Vec::new();
        for (i, t) in inputs.iter().enumerate() {
            let form = self.form(*t)?;
            let ok = matches!(form, Form::Scalar(..) | Form::Text { key: None, .. });
            if !ok {
                return Err(format!("a callback that is given `{t}`"));
            }
            out.push(Param {
                name: format!("p{i}"),
                mode: if t.is_ref() { "&" } else { "" },
                form,
            });
        }
        Ok(out)
    }

    fn returned(&mut self, t: Ty<'tcx>) -> Answer<Form> {
        match self.form(t)? {
            f @ (Form::Scalar(..) | Form::Unit | Form::Never) => Ok(f),
            _ => Err(format!("a callback that returns `{t}`")),
        }
    }

    fn trait_methods(&mut self, of: DefId) -> Answer<Vec<Method>> {
        if self.tcx.trait_def(of).safety.is_unsafe() {
            let name = self.tcx.item_name(of);
            return Err(format!(
                "the trait `{name}`, which is `unsafe` to implement"
            ));
        }
        let mut out = Vec::new();
        for m in self.tcx.associated_item_def_ids(of).to_vec() {
            if self.tcx.def_kind(m) != DefKind::AssocFn {
                return Err(format!(
                    "the trait `{}`, which has more than methods",
                    self.tcx.item_name(of)
                ));
            }
            let sig = self
                .tcx
                .fn_sig(m)
                .instantiate_identity()
                .skip_norm_wip()
                .skip_binder();
            let ty::Ref(_, _, how) = sig.inputs()[0].kind() else {
                return Err(format!(
                    "the trait `{}`, with a method that takes `self`",
                    self.tcx.item_name(of)
                ));
            };
            out.push(Method {
                name: self.tcx.item_name(m).to_string(),
                exclusive: how.is_mut(),
                params: self.given(&sig.inputs()[1..])?,
                ret: self.returned(sig.output())?,
            });
        }
        Ok(out)
    }
}

/// The type that `impl Trait` stands for, if `t` is one.
fn opaque<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<(DefId, GenericArgs<'tcx>)> {
    let ty::Alias(_, a) = t.kind() else {
        return None;
    };
    let ty::AliasTyKind::Opaque { def_id } = a.kind else {
        return None;
    };
    let _ = tcx;
    Some((def_id, a.args))
}

/// A borrow inside a value needs a key.
/// The bridge puts such a value in a box of its own.
fn boxed(form: &Form) -> bool {
    match form {
        Form::Own { .. } => true,
        Form::Option(x) => boxed(x),
        Form::Result(a, b) => boxed(a) || boxed(b),
        Form::Tuple(xs) => xs.iter().any(boxed),
        _ => false,
    }
}

/// Whether Rust lends it only to be read: a number, or an array of these.
fn copied(t: Ty<'_>) -> bool {
    match t.kind() {
        ty::Array(x, _) => copied(*x),
        _ => t.is_numeric() || t.is_bool() || t.is_char(),
    }
}

/// Whether a `!` would have to be passed.
fn never(f: &Form) -> bool {
    match f {
        Form::Never => true,
        Form::Option(x) | Form::Copied(x) => never(x),
        Form::Result(x, y) => never(x) || never(y),
        Form::Tuple(xs) => xs.iter().any(never),
        _ => false,
    }
}

fn needs_value(form: &Form) -> bool {
    match form {
        Form::Text { key, .. } | Form::Lent { key, .. } => key.is_none(),
        Form::Option(x) => needs_value(x),
        Form::Result(x, y) => needs_value(x) || needs_value(y),
        Form::Tuple(xs) => xs.iter().any(needs_value),
        _ => false,
    }
}

/// The lifetimes in `x`, but not those that a `for<'a>` inside it names.
fn free<'tcx>(x: impl ty::TypeVisitable<TyCtxt<'tcx>>) -> impl Iterator<Item = ty::Region<'tcx>> {
    struct All<'tcx>(Vec<ty::Region<'tcx>>);
    impl<'tcx> ty::TypeVisitor<TyCtxt<'tcx>> for All<'tcx> {
        fn visit_region(&mut self, r: ty::Region<'tcx>) {
            if !r.is_bound() {
                self.0.push(r);
            }
        }
    }
    let mut all = All(vec![]);
    x.visit_with(&mut all);
    all.0.into_iter()
}

/// Whether these pairs show that one lifetime outlives another.
fn reaches<'tcx>(
    pairs: &[(ty::Region<'tcx>, ty::Region<'tcx>)],
    long: ty::Region<'tcx>,
    short: ty::Region<'tcx>,
) -> bool {
    let mut open = vec![long];
    let mut seen = HashSet::new();
    while let Some(at) = open.pop() {
        if at == short {
            return true;
        }
        if seen.insert(at) {
            open.extend(pairs.iter().filter(|(l, _)| *l == at).map(|(_, s)| *s));
        }
    }
    false
}

/// `x` with a type in the place of one parameter.
fn put<'tcx>(tcx: TyCtxt<'tcx>, x: Ty<'tcx>, index: u32, by: Ty<'tcx>) -> Ty<'tcx> {
    x.fold_with(&mut ty::BottomUpFolder {
        tcx,
        ty_op: |t| if t.is_param(index) { by } else { t },
        lt_op: |r| r,
        ct_op: |c| c,
    })
}

/// What the parameters in `a` stand for if it is `b`.
fn same<'tcx>(
    a: Ty<'tcx>,
    b: Ty<'tcx>,
    to: &mut HashMap<GenericArg<'tcx>, GenericArg<'tcx>>,
) -> bool {
    if let ty::Param(_) = a.kind() {
        return *to.entry(a.into()).or_insert(b.into()) == b.into();
    }
    match (a.kind(), b.kind()) {
        (ty::Adt(d, xs), ty::Adt(e, ys)) if d == e => {
            xs.iter()
                .zip(ys.iter())
                .all(|(x, y)| match (x.as_type(), y.as_type()) {
                    (Some(x), Some(y)) => same(x, y, to),
                    _ => {
                        to.insert(x, y);
                        true
                    }
                })
        }
        _ => a == b,
    }
}

fn letter(n: usize) -> String {
    format!("k{n}")
}

fn camel(s: &str) -> String {
    s.split('_')
        .map(|w| w[..w.len().min(1)].to_uppercase() + w.get(1..).unwrap_or(""))
        .collect()
}

/// Words that Proverb keeps for itself.
fn clean(name: &str) -> String {
    let taken = [
        "using", "needs", "gives", "logic", "import", "export", "trusted", "snap", "prove",
        "final", "at",
    ];
    if taken.contains(&name) {
        format!("{name}_")
    } else {
        name.trim_start_matches("r#")
            .trim_start_matches('_')
            .to_string()
    }
}
