//! What the Proverb program uses of its Rust crates, read from rustc, and how
//! each function crosses.
use crate::form::{Form, Room, Variant};
use rustc_ast::attr::AttributeExt;
use rustc_hir::def::{CtorKind, DefKind, Res};
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::ty::print::PrintTraitRefExt;
use rustc_middle::ty::{
    self, GenericArg, GenericArgs, Ty, TyCtxt, TypeFoldable, TypeVisitableExt, Upcast,
};
use rustc_span::{Symbol, kw, sym};
use rustc_trait_selection::infer::InferCtxtExt;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

type Answer<T> = Result<T, String>;

/// Ends what is said of a method that Rust doesn't have for its type either, as
/// `flatten` of an iterator over characters.
pub const UNTRUE: &str = ", which isn't true";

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
    /// It is the `next` of an iterator.
    pub next: bool,
    /// Its own type parameters.
    pub types: Vec<TypeParam>,
    /// Those of the type that it belongs to, if it asks more of them.
    pub on: Vec<TypeParam>,
}

/// A type parameter, and the bounds on it that both languages have.
#[derive(Clone, PartialEq)]
pub struct TypeParam {
    pub name: String,
    pub send: bool,
    pub copy: bool,
    pub closed: bool,
    /// Each of the program's types may be moved. rustc says it if one of Rust's may not.
    pub unpin: bool,
    /// Other traits of Rust: the names in Proverb, and in Rust.
    pub traits: Vec<(String, String)>,
    /// Code of the program may own a value, and can let go of it with `&Rust`.
    pub loses: bool,
}

impl TypeParam {
    /// With the bounds of another one too.
    fn and(&mut self, own: &TypeParam) {
        self.send |= own.send;
        self.copy |= own.copy;
        self.closed |= own.closed;
        self.unpin |= own.unpin;
        let more = own.traits.iter().filter(|t| !self.traits.contains(t));
        let more: Vec<_> = more.cloned().collect();
        self.traits.extend(more);
    }

    fn new(name: &str) -> Self {
        Self {
            name: name.into(),
            send: false,
            copy: false,
            closed: false,
            unpin: false,
            traits: vec![],
            loses: false,
        }
    }

    pub fn proverb(&self) -> String {
        let mut bounds = vec![];
        if self.copy {
            bounds.push("Copy");
        } else {
            bounds.push("?Discard");
        }
        if !self.send {
            bounds.push("?Send");
        }
        if self.closed {
            bounds.push("Closed");
        }
        if self.loses {
            bounds.push(LOSES);
        }
        bounds.extend(self.traits.iter().map(|t| t.0.as_str()));
        format!("{}: {}", self.name, bounds.join(" + "))
    }

    /// The shim forgets lifetimes, so all types live forever there.
    pub fn rust(&self) -> String {
        let send = if self.send { " + Send + Sync" } else { "" };
        let copy = if self.copy { " + Copy" } else { "" };
        let unpin = if self.unpin { " + Unpin" } else { "" };
        let traits: String = self.traits.iter().map(|t| format!(" + {}", t.1)).collect();
        format!("{}: 'static{send}{copy}{unpin}{traits}", self.name)
    }

    /// As the function that rustc checks has it.
    fn checked(&self) -> String {
        let mut bounds = vec![];
        bounds.extend(self.send.then_some("Send + Sync"));
        bounds.extend(self.copy.then_some("Copy"));
        bounds.extend(self.closed.then_some("'static"));
        bounds.extend(self.unpin.then_some("Unpin"));
        bounds.extend(self.traits.iter().map(|t| t.1.as_str()));
        format!("{}: {}", self.name, bounds.join(" + "))
    }
}

/// What `Type` says of a value that generic code of the program owns
/// (`rust.generic.types`).
pub const LOSES: &str = "Drop<Needs = Rust, NeedsMut = (), Gives = ()>";

/// The name of a trait with its arguments, lifetimes, type parameters, the type that
/// has it, and the types that belong to the trait for it.
pub type Implement = (
    String,
    Vec<String>,
    Vec<TypeParam>,
    String,
    Vec<(String, String)>,
);

/// A trait of Rust that a program can implement (`rust.generic.implement`), or
/// that a type has which Rust chooses (`rust.generic.picked`).
pub struct Trait {
    /// Its path in Rust, with its arguments.
    pub rust: String,
    pub members: Vec<Member>,
    /// With any, only types that Rust chooses have the trait yet.
    pub parts: Vec<Part>,
}

/// An associated type of a trait.
#[derive(Clone)]
pub struct Part {
    /// Its name and bounds.
    pub of: TypeParam,
    /// What the bounds fix: of which of the traits, which associated type, and
    /// to what, where `Self0` stands for `Self`.
    pub fixed: Vec<(String, String, String)>,
}

impl Part {
    /// `type Struct: SerializeStruct<Ok = Self::Ok>`
    pub fn proverb(&self) -> String {
        let mut of = self.of.clone();
        for (name, _) in &mut of.traits {
            let fixed = self.fixed.iter().filter(|(of, ..)| of == name);
            let fixed: Vec<_> = fixed.map(|(_, x, to)| format!("{x} = {to}")).collect();
            *name = crate::form::applied(name, &fixed);
        }
        of.proverb()
    }
}

/// `FnMut(&T, u32) -> bool` as a trait with one method, which a closure of the
/// program implements (`rust.generic.kept`).
pub struct Call {
    /// `Fn`, `FnMut` or `FnOnce`.
    pub kind: &'static str,
    /// The type parameters that the closure's types mention.
    pub params: Vec<String>,
    /// How many of them occur in what it is given. Each of the others is an
    /// associated type, which the closure decides.
    pub given: usize,
    /// The types of its parameters in Rust, with a lifetime for each borrow.
    pub inputs: Vec<String>,
    pub lives: usize,
    pub output: String,
    pub function: Function,
}

/// What a closure is given and returns, as a function has it.
type Shape<'tcx> = (DefId, Ty<'tcx>, Ty<'tcx>);

/// The associated type for the type parameter `i` that only the result has.
pub fn output(i: usize) -> String {
    match i {
        0 => "Output".into(),
        _ => format!("Output{}", i + 1),
    }
}

fn applied_call(name: &str, types: &[String], given: usize) -> String {
    let decided = (types[given..].iter().enumerate()).map(|(i, t)| format!("{} = {t}", output(i)));
    let all: Vec<_> = types[..given].iter().cloned().chain(decided).collect();
    crate::form::applied(name, &all)
}

/// A member that has no default.
pub struct Member {
    /// The function that calls it, where `Self0` stands for `Self`.
    pub function: Function,
    /// Its signature in Rust, as an implementation writes it.
    pub header: String,
    /// The type parameters for which Rust chooses a type, and their traits.
    pub picked: Vec<(String, String)>,
}

pub struct Handle {
    pub name: String,
    pub rust: String,
    pub keys: Vec<String>,
    pub send: bool,
    /// Its destructor may read what it borrows.
    pub drops: bool,
    pub enters: bool,
    /// Nothing for a type with type parameters.
    pub room: Option<Room>,
    pub types: Vec<TypeParam>,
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
    /// Names for types that Proverb writes itself, as `[u8; 16]`.
    pub aliases: Vec<(String, String)>,
    /// Rust's traits that bounds name, without their members: how many type
    /// parameters each has, and the types that belong to it.
    pub bounds: Vec<(String, usize, Vec<String>)>,
    /// Those of them that a program can implement.
    pub members: BTreeMap<String, Trait>,
    /// Those that stand for the types of closures.
    pub calls: BTreeMap<String, Call>,
    /// What they are implemented for, as rustc says: the trait, type parameters,
    /// the type, and the types that belong to the trait.
    pub implement: Vec<Implement>,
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
    /// What the names of the C functions end with.
    pub names: String,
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
                "names" => used.names = name.into(),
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
    /// The generic types that are generic in Proverb, by their Proverb names.
    generic: HashMap<DefId, String>,
    /// What these ask of their type parameters.
    declared: HashMap<DefId, Vec<TypeParam>>,
    /// The traits in bounds, where `Self` is the type that has the bound.
    bounding: RefCell<BTreeMap<String, ty::TraitRef<'tcx>>>,
    /// What one of them asks of the types that belong to it, as `Item = char` of an
    /// `IntoIterator`, with `Self` for the type that has it.
    parts: RefCell<BTreeMap<String, Vec<ty::Clause<'tcx>>>>,
    /// Whether types that belong to a parameter have a form now, as `S::Ok`.
    projects: bool,
    /// Whether a program can implement these, and if not why.
    tried: HashMap<String, Answer<()>>,
    /// The closure types that bounds ask for, with the trait for each and its
    /// name in Rust.
    called: HashMap<Shape<'tcx>, (String, String)>,
    /// The traits for closures, by what is the same for all type arguments.
    shapes: HashMap<Shape<'tcx>, String>,
    /// What holds of the type parameters of the type that is read.
    env: ty::ParamEnv<'tcx>,
    /// The same, as both languages write it.
    on: Vec<TypeParam>,
    /// What is known without what a trait asks of the type parameters, which has to
    /// be said.
    bare: Option<ty::TypingEnv<'tcx>>,
    /// The trait whose methods a generic type gets now, and what it asks.
    with: Option<(ty::TraitRef<'tcx>, Vec<ty::Clause<'tcx>>)>,
    /// Type parameters that stand for types that belong to others, as `I_Item` for
    /// `I::Item`.
    more: Vec<Ty<'tcx>>,
    /// The associated types that bounds say something of, for each trait.
    equal: RefCell<BTreeMap<String, BTreeMap<String, DefId>>>,
    /// Generic types at known arguments, such as `UInt<UTerm, B1>`, that another
    /// type with a bound has as its argument, with their names in Proverb.
    within: BTreeMap<String, Ty<'tcx>>,
    /// Traits with type parameters in bounds.
    open: RefCell<BTreeMap<String, DefId>>,
}

/// Where the numbers of a type's own parameters start. A method has others.
const OWN: u32 = 2000;
/// Stands for the type parameters of the function that rustc checks.
const TYPES: &str = "/*types*/";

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
            generic: HashMap::new(),
            declared: HashMap::new(),
            bounding: RefCell::default(),
            parts: RefCell::default(),
            projects: false,
            tried: HashMap::new(),
            called: HashMap::new(),
            shapes: HashMap::new(),
            env: ty::ParamEnv::empty(),
            on: vec![],
            bare: None,
            with: None,
            more: vec![],
            equal: RefCell::default(),
            within: BTreeMap::new(),
            open: RefCell::default(),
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
        // `Map` before `Table = Map<String, Value>`, which is one of its instances then
        let mut items: Vec<_> = items.into_iter().collect();
        items.sort_by_key(|(_, id)| {
            let own = matches!(self.tcx.def_kind(*id), DefKind::Struct | DefKind::Enum);
            !own || self.tcx.generics_of(*id).own_params.is_empty()
        });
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
                    let krate = t.ty_adt_def().map(|d| d.did().krate);
                    self.crates.extend(krate.filter(|k| !self.in_std(*k)));
                    if krate.is_some_and(|k| self.in_std(k)) && self.in_std(id.krate) {
                        asked.insert(t);
                    }
                    if t.has_non_region_param() {
                        let known = match t.kind() {
                            ty::Adt(def, _) if self.tcx.def_kind(id) != DefKind::TyAlias => {
                                self.generic(def.did(), Some(name))
                            }
                            _ => Err("an alias with type parameters".into()),
                        };
                        match known {
                            Ok(known) => {
                                let names = self.facts.names.entry(module).or_default();
                                names.push((name.clone(), known));
                                if !self.used.deep || !self.in_std(id.krate) {
                                    asked.insert(self.identity(id));
                                }
                            }
                            Err(why) => self.facts.wrong.push(wrong(why)),
                        }
                        continue;
                    }
                    // `pub type Bytes = [u8; 16]`, and `Table = Map<String, Value>`
                    let whole = self.is_whole(t) && self.applied(t).is_ok();
                    if !t.is_adt() || whole {
                        let of = match free(t).next() {
                            Some(_) => Err("an alias with lifetimes".into()),
                            None => self.form(t),
                        };
                        match of {
                            Ok(of) => {
                                let mut own = format!("{}_{name}", self.tcx.crate_name(id.krate));
                                while self.taken.contains_key(&own) {
                                    own += "_";
                                }
                                self.taken.insert(own.clone(), t);
                                self.facts.aliases.push((own.clone(), of.proverb()));
                                let names = self.facts.names.entry(module).or_default();
                                names.push((name.clone(), own));
                            }
                            Err(why) => self.facts.wrong.push(wrong(why)),
                        }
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
                    match self.implementable(id) {
                        Ok(known) => known,
                        Err(why) => {
                            self.facts.left_out.push(format!("{whole}: {why}"));
                            self.facts.traits.insert(name.clone());
                            name.clone()
                        }
                    }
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
        let names: HashSet<String> = functions.iter().map(|f| f.1.clone()).collect();
        for (id, name, whole) in functions {
            let args = self.tcx.mk_args(&[]);
            let before = self.facts.left_out.len();
            let mut found = self.function(id, args, &name, None);
            // `rand::random_bool` is no form of `rand::random`
            found.retain(|f| f.name == name || !names.contains(&f.name));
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
        loop {
            // the members of a trait may name more types
            let all = self.bounding.borrow().clone();
            for (name, of) in all {
                let _ = self.trait_members(&name, of);
            }
            if self.queue.is_empty() {
                break;
            }
            self.all_members(&show, &asked);
        }
        self.implementations();
        self.all_members(&show, &asked);
        self.facts.left_out.sort();
        self.facts.left_out.dedup();
        self.facts
    }

    /// The methods of each type that is named so far.
    fn all_members(&mut self, show: &Option<Vec<String>>, asked: &HashSet<Ty<'tcx>>) {
        while let Some(t) = self.queue.pop_front() {
            // a survey is of the crates that the program names, not of all that they return
            let krate = t.ty_adt_def().map(|d| d.did().krate);
            let everything = self.everything;
            self.everything &= match show {
                // Types may return new types without end, as iterators do.
                Some(_) => asked.contains(&t),
                None => asked.contains(&t) || krate.is_some_and(|k| self.crates.contains(&k)),
            };
            self.members(t);
            self.everything = everything;
        }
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

    /// A generic type with its own type parameters as arguments. Those with a
    /// default have it.
    fn identity(&self, id: DefId) -> Ty<'tcx> {
        let tcx = self.tcx;
        let args = ty::GenericArgs::for_item(tcx, id, |p, before| {
            if matches!(p.kind, ty::GenericParamDefKind::Lifetime) {
                return tcx.lifetimes.re_static.into();
            }
            match p.default_value(tcx) {
                Some(d) => d.instantiate(tcx, before).skip_norm_wip(),
                None => {
                    // `Pin<Ptr>` is beside Proverb's own `Ptr`
                    let known = ["Ptr", "Ref", "RefMut", "Option", "Result", "String", "Rust"];
                    let name = match known.contains(&p.name.as_str()) {
                        true => Symbol::intern(&format!("{}T", p.name)),
                        false => p.name,
                    };
                    Ty::new_param(tcx, OWN + p.index, name).into()
                }
            }
        });
        tcx.type_of(id).instantiate(tcx, args).skip_norm_wip()
    }

    /// What the declaration of a type asks of its type parameters.
    fn declared_bounds(&mut self, id: DefId) -> Answer<Vec<TypeParam>> {
        let tcx = self.tcx;
        let ty::Adt(def, args) = self.identity(id).kind() else {
            return Err("an alias with type parameters".into());
        };
        // with its own lifetimes
        let own = ty::GenericArgs::identity_for_item(tcx, id);
        let args =
            tcx.mk_args_from_iter(args.iter().zip(own).map(|(x, own)| match x.as_region() {
                Some(_) => own,
                None => x,
            }));
        let t = Ty::new_adt(tcx, *def, args);
        let env = self.assume(t, &self.sized());
        let before = std::mem::replace(&mut self.env, env);
        let clauses = tcx.clauses_of(id).instantiate(tcx, args);
        let clauses: Vec<_> = (clauses.into_iter())
            .map(|c| c.0.skip_norm_wip())
            .filter(|c| !self.implied(*c, [t]))
            .collect();
        if let Err(why) = self.closures(&clauses) {
            self.env = before;
            return Err(why);
        }
        let params = args.iter().filter_map(|x| x.as_type());
        let found = params
            .filter_map(|x| match x.kind() {
                ty::Param(p) => Some(self.bounds(&clauses, x, p.name.as_str(), true)),
                _ => None,
            })
            .collect::<Answer<Vec<_>>>();
        self.env = before;
        // every use of the type would have to show that `N: ArrayLength<T>`
        if (found.iter().flatten()).any(|one| one.traits.iter().any(|x| x.0.contains("_of<"))) {
            return Err("a bound by a trait with a type parameter".into());
        }
        found
    }

    /// The Proverb name of a type that is generic there too.
    fn generic(&mut self, id: DefId, wanted: Option<&str>) -> Answer<String> {
        if let Some(name) = self.generic.get(&id) {
            return Ok(name.clone());
        }
        let params = &self.tcx.generics_of(id).own_params;
        if (params.iter()).any(|p| matches!(p.kind, ty::GenericParamDefKind::Const { .. })) {
            return Err("a const parameter".into());
        }
        let t = self.identity(id);
        let types = self.declared_bounds(id)?;
        let env = ty::TypingEnv::new(self.assume(t, &self.sized()), self.env().typing_mode());
        if !t.is_sized(self.tcx, env) {
            return Err(format!("the type `{t}`, which has no fixed size"));
        }
        self.declared.insert(id, types);
        let own = self.tcx.item_name(id).to_string();
        let name = self.name(t, Some(wanted.unwrap_or(&own)));
        self.generic.insert(id, name.clone());
        Ok(name)
    }

    /// Whether `T: 'a` follows from these types, as it does from `&'a T`. Then
    /// rustc takes it for granted, and nobody has to show it.
    fn implied(&self, clause: ty::Clause<'tcx>, by: impl IntoIterator<Item = Ty<'tcx>>) -> bool {
        let ty::ClauseKind::TypeOutlives(o) = clause.kind().skip_binder() else {
            return false;
        };
        let (t, r) = (o.0, o.1);
        let parts = by
            .into_iter()
            .flat_map(|x| x.walk())
            .filter_map(|x| x.as_type());
        !r.is_static()
            && parts.into_iter().any(|x| match x.kind() {
                ty::Ref(own, of, _) => *own == r && of.walk().any(|x| x == t.into()),
                ty::Adt(def, args) => {
                    let own = self.tcx.clauses_of(def.did()).instantiate(self.tcx, *args);
                    own.into_iter().any(|(c, _)| c.skip_norm_wip() == clause)
                }
                _ => false,
            })
    }

    /// The same without lifetimes.
    fn still(&self, args: GenericArgs<'tcx>) -> GenericArgs<'tcx> {
        ty::fold_regions(self.tcx, args, |_, _| self.tcx.lifetimes.re_static)
    }

    /// The trait of Proverb that stands for one of Rust in a bound on `me`
    /// (`rust.generic.bounds`), and its path in Rust.
    fn bound(&self, of: ty::TraitRef<'tcx>, me: Ty<'tcx>) -> Option<(String, String)> {
        let tcx = self.tcx;
        if of.self_ty() != me || tcx.is_fn_trait(of.def_id) || of.has_escaping_bound_vars() {
            return None;
        }
        // one that its crate doesn't name in public
        if !self.visible(of.def_id) {
            return None;
        }
        // a function has no `Self`, so its bound is `T: Into<T>`
        let path = crate::named!(of.print_only_trait_path().to_string());
        let own = Ty::new_param(tcx, 0, kw::SelfUpper);
        let args = of.args.iter().map(|a| match a.as_type() {
            Some(t) if t == me => own.into(),
            _ => a,
        });
        let args = tcx.mk_args_from_iter(args);
        let rest = &args.as_slice()[1..];
        let closed = |a: &GenericArg<'tcx>| match a.as_type() {
            Some(t) => t == own || !t.has_non_region_param() && free(t).next().is_none(),
            None => false,
        };
        // `S: Sum<T>` is a bound by a trait with a type parameter
        let open = |a: &GenericArg<'tcx>| {
            let t = a.as_type()?;
            matches!(t.kind(), ty::Param(p) if p.index >= OWN && t != own).then_some(t)
        };
        let given: Vec<_> = rest.iter().filter_map(open).collect();
        if !given.is_empty() {
            return match given.len() == rest.len() {
                true => Some((self.open_bound(of.def_id, &given), path)),
                false => None,
            };
        }
        if !rest.iter().all(closed) {
            return None;
        }
        let mut name = format!("rust_{}", tcx.item_name(of.def_id));
        for t in rest
            .iter()
            .filter_map(|a| a.as_type())
            .filter(|t| *t != own)
        {
            name += "_";
            name += &self.short(t);
        }
        let of = ty::TraitRef::new_from_args(tcx, of.def_id, args);
        let mut all = self.bounding.borrow_mut();
        // two traits of one name
        while all.get(&name).is_some_and(|known| *known != of) || self.taken.contains_key(&name) {
            name += "_";
        }
        all.insert(name.clone(), of);
        Some((name, path))
    }

    /// `rust_Sum_of<T>`, for the trait `Sum<T>` with any `T`.
    fn open_bound(&self, id: DefId, given: &[Ty<'tcx>]) -> String {
        let mut name = format!("rust_{}_of", self.tcx.item_name(id));
        let mut all = self.open.borrow_mut();
        while all.get(&name).is_some_and(|known| *known != id)
            || self.taken.contains_key(&name)
            || self.bounding.borrow().contains_key(&name)
        {
            name += "_";
        }
        all.insert(name.clone(), id);
        let given: Vec<_> = given.iter().map(|t| t.to_string()).collect();
        crate::form::applied(&name, &given)
    }

    /// The same with what is asked of the types that belong to it, as
    /// `IntoIterator<Item: Into<Str>>`.
    fn bound_with(
        &self,
        of: ty::TraitRef<'tcx>,
        me: Ty<'tcx>,
        parts: &[ty::Clause<'tcx>],
    ) -> Option<(String, String)> {
        let tcx = self.tcx;
        let (name, path) = self.bound(of, me)?;
        // `Item = I_Item`, where the program's types decide what that is
        let mut equal = vec![];
        let mut rest = vec![];
        for c in parts {
            let (on, which) = part(tcx, *c).expect("a part");
            if on != of {
                continue;
            }
            let of = c.as_projection_clause().and_then(|c| c.no_bound_vars());
            match of.and_then(|of| Some((of.def_id(), of.term.as_type()?))) {
                Some((id, t)) if self.more.contains(&t) => equal.push((which, id, t)),
                _ => rest.push(*c),
            }
        }
        if !equal.is_empty() {
            if !rest.is_empty() || name.contains('<') {
                return None;
            }
            let mut all = self.equal.borrow_mut();
            let all = all.entry(name.clone()).or_default();
            let mut says = vec![];
            for (which, id, t) in equal {
                all.insert(which.to_string(), id);
                let one = format!("{which} = {t}");
                if !says.contains(&one) {
                    says.push(one);
                }
            }
            let says = says.join(", ");
            let path = match path.strip_suffix('>') {
                Some(path) => format!("{path}, {says}>"),
                None => format!("{path}<{says}>"),
            };
            return Some((format!("{name}<{says}>"), path));
        }
        if name.contains('<') {
            return rest.is_empty().then_some((name, path));
        }
        let own = Ty::new_param(tcx, 0, kw::SelfUpper);
        let mut asked: BTreeMap<Symbol, BTreeSet<String>> = BTreeMap::new();
        let mut label = name.clone();
        let mut all = vec![];
        for c in parts {
            let (on, which) = part(tcx, *c).expect("a part");
            if on != of {
                continue;
            }
            let c = self.replaced(*c, me, own);
            let (says, short) = match c.kind().skip_binder() {
                ty::ClauseKind::Trait(t) => {
                    let id = t.def_id();
                    if self.sized().contains(&Some(id)) {
                        continue;
                    }
                    let rest = &t.trait_ref.args.as_slice()[1..];
                    if rest.iter().any(|a| a.as_type().is_none_or(|t| !closed(t)))
                        || !id.is_local() && !tcx.visible_parent_map(()).contains_key(&id)
                    {
                        return None;
                    }
                    let rest: String = (rest.iter().filter_map(|a| a.as_type()))
                        .map(|t| format!("_{}", self.short(t)))
                        .collect();
                    let path = t.trait_ref.print_only_trait_path().to_string();
                    (path, format!("{}{rest}", tcx.item_name(id)))
                }
                ty::ClauseKind::Projection(p) => {
                    let is = p.term.as_type().filter(|t| closed(*t))?;
                    (format!("= {is}"), self.short(is))
                }
                ty::ClauseKind::TypeOutlives(o) if o.1.is_static() => {
                    ("'static".into(), "static".into())
                }
                _ => return None,
            };
            if asked.entry(which).or_default().insert(crate::named!(says)) {
                label += &format!("_{which}_{short}");
            }
            all.push(c);
        }
        if asked.is_empty() {
            return Some((name, path));
        }
        let asked = asked.into_iter().map(|(which, says)| {
            let (is, rest): (Vec<_>, Vec<_>) = says.into_iter().partition(|x| x.starts_with("= "));
            match &is[..] {
                [] => format!("{which}: {}", rest.join(" + ")),
                // rustc has checked the rest of a type that is known
                [is, ..] => format!("{which} {is}"),
            }
        });
        let asked = asked.collect::<Vec<_>>().join(", ");
        let path = match path.strip_suffix('>') {
            Some(path) => format!("{path}, {asked}>"),
            None => format!("{path}<{asked}>"),
        };
        let of = self.bounding.borrow()[&name];
        let (mut known, mut bounding) = (self.parts.borrow_mut(), self.bounding.borrow_mut());
        while self.taken.contains_key(&label)
            || (bounding.get(&label))
                .is_some_and(|other| *other != of || known.get(&label) != Some(&all))
        {
            label += "_";
        }
        bounding.insert(label.clone(), of);
        known.insert(label.clone(), all);
        Some((label, path))
    }

    /// With one type in place of another.
    fn replaced(&self, c: ty::Clause<'tcx>, old: Ty<'tcx>, new: Ty<'tcx>) -> ty::Clause<'tcx> {
        c.fold_with(&mut ty::BottomUpFolder {
            tcx: self.tcx,
            ty_op: |t| if t == old { new } else { t },
            lt_op: |r| r,
            ct_op: |c| c,
        })
    }

    fn for_self(&self, c: ty::Clause<'tcx>, t: Ty<'tcx>) -> ty::Clause<'tcx> {
        self.replaced(c, Ty::new_param(self.tcx, 0, kw::SelfUpper), t)
    }

    /// Whether rustc says that it is so, for every lifetime in it.
    fn holds(&self, c: ty::Clause<'tcx>) -> bool {
        let (tcx, mode) = (self.tcx, ty::TypingEnv::fully_monomorphized());
        let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(mode);
        let ocx = rustc_trait_selection::traits::ObligationCtxt::new(&infcx);
        let cause = rustc_middle::traits::ObligationCause::dummy();
        ocx.register_obligation(rustc_infer::traits::Obligation::new(tcx, cause, env, c));
        matches!(
            ocx.evaluate_obligations_error_on_ambiguity(),
            rustc_infer::traits::TraitErrors::NoErrors
        ) && (ocx.resolve_regions(rustc_hir::def_id::CRATE_DEF_ID, env, [])).is_empty()
    }

    /// What the type parameters in `t` have to be, or else to have, which is added
    /// to `clauses`, if `parts` are asked of `t`. `None` if they can't hold.
    fn parts_of(
        &self,
        parts: &[ty::Clause<'tcx>],
        t: Ty<'tcx>,
        mut known: Known<'tcx>,
        clauses: &mut Vec<ty::Clause<'tcx>>,
    ) -> Option<Known<'tcx>> {
        for c in parts {
            let c = self.for_self(*c, t);
            match c.kind().skip_binder() {
                ty::ClauseKind::Projection(p) => {
                    let item = p
                        .projection_term
                        .expect_ty()
                        .to_ty(self.tcx, ty::IsRigid::No);
                    let item = self.named_through(item);
                    if !same(item, p.term.as_type()?, &mut known) {
                        return None;
                    }
                }
                _ => clauses.push(self.named_through(c)),
            }
        }
        // they have to hold for the types that are known now
        let put = |c: &ty::Clause<'tcx>| {
            (known.iter()).fold(*c, |c, (old, new)| match (old.as_type(), new.as_type()) {
                (Some(old), Some(new)) => self.replaced(c, old, new),
                _ => c,
            })
        };
        let now: Vec<_> = clauses.iter().map(put).collect();
        if now
            .iter()
            .any(|c| !c.has_non_region_param() && !self.holds(*c))
        {
            return None;
        }
        *clauses = now;
        Some(known)
    }

    /// The type with a lifetime of its own in each place, and their names.
    fn for_each_lifetime(&self, t: Ty<'tcx>) -> (Ty<'tcx>, Vec<String>) {
        let mut keys = vec![];
        let t = ty::fold_regions(self.tcx, t, |_, _| {
            keys.push(letter(keys.len() + 1));
            let name = Symbol::intern(&format!("'f{}", keys.len()));
            let index = 3000 + keys.len() as u32;
            ty::Region::new_early_param(self.tcx, ty::EarlyParamRegion { index, name })
        });
        (t, keys)
    }

    /// What each implementation of a trait for `t` asks, if it is one for every
    /// lifetime in `t`, and not only for `'static` or for two that are one. With
    /// what the type parameters in `t` have to be: `char`, for `Vec<T>` to be a
    /// `FromIterator<char>`.
    fn headers(
        &self,
        of: DefId,
        t: Ty<'tcx>,
        args: GenericArgs<'tcx>,
        lifetimes: usize,
    ) -> Vec<(Vec<ty::Clause<'tcx>>, Known<'tcx>)> {
        let tcx = self.tcx;
        let mut all = vec![];
        for imp in tcx.all_impls(of) {
            let header = tcx.impl_trait_header(imp);
            let found = header.trait_ref.instantiate_identity().skip_norm_wip();
            let own: HashSet<_> = free(found.self_ty()).filter(|r| !r.is_static()).collect();
            let (mut to, mut known) = (HashMap::new(), HashMap::new());
            if header.polarity != ty::ImplPolarity::Positive
                || own.len() != lifetimes && !matches!(found.self_ty().kind(), ty::Param(_))
                || !fits(found.self_ty(), t, &mut to, &mut known)
            {
                continue;
            }
            let own = ty::GenericArgs::identity_for_item(tcx, imp);
            let own = own.iter().map(|a| to.get(&a).copied().unwrap_or(a));
            let own = tcx.mk_args_from_iter(own);
            let has = header.trait_ref.instantiate(tcx, own).skip_norm_wip().args;
            let fits = |(has, asks): (GenericArg<'tcx>, GenericArg<'tcx>)| {
                has == asks
                    || (has.as_type().zip(asks.as_type()))
                        .is_some_and(|(has, asks)| same(has, asks, &mut known))
            };
            if !has.iter().zip(args).skip(1).all(fits) {
                continue;
            }
            known.retain(|old, new| old != new);
            // no `T` is a `Box<T>`
            if known.values().any(|t| t.has_param()) {
                continue;
            }
            let clauses = tcx.clauses_of(imp).instantiate(tcx, own);
            let mut clauses: Vec<_> = (clauses.into_iter()).map(|c| c.0.skip_norm_wip()).collect();
            // the `T` of `impl<T, N: ArrayLength<T>> ArrayLength<T> for UInt<N, B0>`
            for (old, new) in &known {
                if let (Some(old), Some(new)) = (old.as_type(), new.as_type())
                    && matches!(old.kind(), ty::Param(p) if p.index < OWN)
                {
                    clauses = (clauses.into_iter())
                        .map(|c| self.replaced(c, old, new))
                        .collect();
                }
            }
            if clauses.iter().all(|c| free(*c).all(|r| r.is_static())) {
                all.push((clauses, known));
            }
        }
        all
    }

    /// Whether types have the trait because they have another. The function
    /// pointers, which are all there is of `FnPtr`, don't count.
    fn follows(&self, id: DefId) -> bool {
        let tcx = self.tcx;
        let pointers = tcx.lang_items().fn_ptr_trait();
        tcx.trait_impls_of(id).blanket_impls().iter().any(|i| {
            let clauses = tcx.clauses_of(*i).instantiate_identity(tcx);
            !clauses.into_iter().any(|(c, _)| {
                let c = c.skip_norm_wip().as_trait_clause();
                c.is_some_and(|c| Some(c.def_id()) == pointers)
            })
        })
    }

    /// The name of a trait that a program can implement, with the defaults of
    /// its type parameters.
    fn implementable(&mut self, id: DefId) -> Answer<String> {
        let tcx = self.tcx;
        let me = self.me();
        let mut left = false;
        let args = GenericArgs::for_item(tcx, id, |p, before| {
            if p.index == 0 {
                return me.into();
            }
            p.default_value(tcx).map_or_else(
                || {
                    left = true;
                    tcx.mk_param_from_def(p)
                },
                |d| d.instantiate(tcx, before).skip_norm_wip(),
            )
        });
        if left {
            return Err("a trait with parameters".into());
        }
        let of = ty::TraitRef::new_from_args(tcx, id, args);
        let (name, _) = self
            .bound(of, me)
            .ok_or("a trait that has no name in Proverb")?;
        let of = self.bounding.borrow()[&name];
        self.trait_members(&name, of)?;
        Ok(name)
    }

    /// Stands for `Self` in the functions of a trait.
    fn me(&self) -> Ty<'tcx> {
        Ty::new_param(self.tcx, OWN + 900, Symbol::intern("Self0"))
    }

    /// The members of a trait that an implementation has to have.
    fn trait_members(&mut self, name: &str, of: ty::TraitRef<'tcx>) -> Answer<()> {
        self.trait_read(name, of, false)
    }

    /// With `chosen`, only what Rust chooses has to have the trait, so the program
    /// calls its members, and those without a form are left out.
    fn trait_read(&mut self, name: &str, of: ty::TraitRef<'tcx>, chosen: bool) -> Answer<()> {
        if let Some(known) = self.tried.get(name)
            && (known.is_ok() || !chosen)
        {
            return known.clone();
        }
        // rustc says who has such a bound, and the program can't call its members
        if self.parts.borrow().contains_key(name) {
            return Err("a bound on a type that belongs to another".into());
        }
        // one that needs itself needs no more
        self.tried.insert(name.into(), Ok(()));
        let found = self.read_members(name, of, chosen);
        let known = match found {
            Ok((members, parts)) => {
                let path = of.print_only_trait_path();
                let rust = crate::named!(path.to_string());
                let found = Trait {
                    rust,
                    members,
                    parts,
                };
                self.facts.members.insert(name.into(), found);
                Ok(())
            }
            Err(why) => Err(format!(
                "the trait `{}`, with {why}",
                self.tcx.item_name(of.def_id)
            )),
        };
        self.tried.insert(name.into(), known.clone());
        known
    }

    fn read_members(
        &mut self,
        name: &str,
        of: ty::TraitRef<'tcx>,
        chosen: bool,
    ) -> Answer<(Vec<Member>, Vec<Part>)> {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        if tcx.trait_def(of.def_id).safety.is_unsafe() {
            return Err("an `unsafe` implementation".into());
        }
        if [lang.copy_trait(), lang.drop_trait()].contains(&Some(of.def_id)) {
            return Err("a meaning of its own in Proverb".into());
        }
        let me = self.me();
        let args = tcx.mk_args_from_iter(of.args.iter().map(|a| match a.as_type() {
            Some(x) if x.is_param(0) => me.into(),
            _ => a,
        }));
        let mut out = vec![];
        let mut parts = vec![];
        let all = tcx.associated_item_def_ids(of.def_id).to_vec();
        let typed = all.iter().any(|id| tcx.def_kind(*id) == DefKind::AssocTy);
        for id in all {
            let item = tcx.associated_item(id);
            if chosen && tcx.def_kind(id) == DefKind::AssocTy {
                parts.push(self.part(id, args)?);
                continue;
            }
            if item.defaultness(tcx).has_value() {
                continue;
            }
            if tcx.def_kind(id) != DefKind::AssocFn {
                return Err(format!("`{}`, which isn't a function", item.name()));
            }
            // one with types of its own can't be implemented by a program yet
            match self.member(id, args, name, typed) {
                Ok(member) => out.push(member),
                Err(_) if typed => {}
                Err(why) => return Err(why),
            }
        }
        Ok((out, parts))
    }

    /// An associated type, with the bounds that Proverb has.
    fn part(&mut self, id: DefId, args: GenericArgs<'tcx>) -> Answer<Part> {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        let name = tcx.item_name(id).to_string();
        if !tcx.generics_of(id).own_params.is_empty() {
            return Err(format!("`{name}`, which has parameters"));
        }
        let me = Ty::new_projection(tcx, ty::IsRigid::No, id, args);
        let mut of = TypeParam::new(&name);
        of.loses = true;
        let (mut send, mut sync) = (false, false);
        let mut fixed = vec![];
        let clauses = tcx.explicit_item_bounds(id);
        let clauses: Vec<_> = (clauses.iter_instantiated_copied(tcx, args))
            .map(|c| c.skip_norm_wip().0)
            .collect();
        for c in &clauses {
            match c.kind().skip_binder() {
                ty::ClauseKind::Trait(t) if t.self_ty() == me => {
                    let known = t.def_id();
                    if self.sized().contains(&Some(known)) {
                        continue;
                    }
                    send |= tcx.is_diagnostic_item(sym::Send, known);
                    sync |= lang.sync_trait() == Some(known);
                    of.copy |= lang.copy_trait() == Some(known);
                    if tcx.trait_is_auto(known) || lang.copy_trait() == Some(known) {
                        continue;
                    }
                    // without one that has no form (`rust.generic.bounds`)
                    let Some(one) = self.bound(t.trait_ref, me) else {
                        continue;
                    };
                    let trait_ref = self.bounding.borrow()[&one.0];
                    if self.trait_read(&one.0, trait_ref, true).is_ok() {
                        of.traits.push(one);
                    }
                }
                ty::ClauseKind::TypeOutlives(o) if o.0 == me => of.closed |= o.1.is_static(),
                _ => {}
            }
        }
        for c in &clauses {
            if let ty::ClauseKind::Projection(p) = c.kind().skip_binder()
                && let Some(to) = p.term.as_type()
                && let Some((around, _)) = self.bound(p.projection_term.trait_ref(tcx), me)
                && of.traits.iter().any(|t| t.0 == around)
            {
                let which = tcx.item_name(p.def_id()).to_string();
                let before = std::mem::replace(&mut self.projects, true);
                let form = self.form(to);
                self.projects = before;
                fixed.push((around, which, form?.proverb()));
            }
        }
        of.send = send && sync;
        if of.copy {
            return Err(format!("`{name}`, which is `Copy`"));
        }
        Ok(Part { of, fixed })
    }

    fn member(
        &mut self,
        id: DefId,
        args: GenericArgs<'tcx>,
        of: &str,
        chosen: bool,
    ) -> Answer<Member> {
        let tcx = self.tcx;
        let me = self.me();
        let name = tcx.item_name(id).to_string();
        let no = |why: String| format!("`{name}`, which has {why}");
        let env = self.assume(me, &self.sized());
        let before = (
            std::mem::replace(&mut self.env, env),
            std::mem::take(&mut self.keys),
        );
        let projects = std::mem::replace(&mut self.projects, true);
        let found = self.instances(id, args, &name, Some(me));
        self.projects = projects;
        let keys;
        (self.env, keys) = (before.0, std::mem::replace(&mut self.keys, before.1));
        let mut found = found.map_err(no)?;
        if !keys.is_empty() {
            return Err(no("a lifetime".into()));
        }
        if found.is_empty() {
            return Err(no("a type parameter that no type here fits".into()));
        }
        let mut function = found.remove(0);
        if function.waits {
            return Err(no("a future".into()));
        }
        // with the arguments of the trait, for `PartialEq<u32>`
        let plain = crate::named!(tcx.def_path_str(self.bounding.borrow()[of].def_id));
        // the trait says by itself what it asks of its type
        let path = self.bounding.borrow()[of];
        let args = path.args.iter().map(|a| match a.as_type() {
            Some(t) if t.is_param(0) => self.me().into(),
            _ => a,
        });
        let args = tcx.mk_args_from_iter(args);
        let path = ty::TraitRef::new_from_args(tcx, path.def_id, args).print_only_trait_path();
        let path = crate::named!(path.to_string());
        for text in [&mut function.rust, &mut function.check] {
            *text = text.replace(&format!(" as {plain}>"), &format!(" as {path}>"));
        }
        function.on = vec![TypeParam {
            name: "Self0".into(),
            send: false,
            copy: false,
            closed: false,
            unpin: false,
            traits: vec![(of.to_string(), path)],
            loses: false,
        }];
        if chosen {
            if (function.args.iter()).any(|a| matches!(a, Arg::Call(_))) {
                return Err(no("a closure".into()));
            }
            return Ok(Member {
                function,
                header: String::new(),
                picked: vec![],
            });
        }
        let mut picked = vec![];
        for t in &function.types {
            let [(one, _)] = &t.traits[..] else {
                return Err(no(format!(
                    "the parameter `{}` with several bounds",
                    t.name
                )));
            };
            if t.send || t.copy || t.closed {
                return Err(no(format!(
                    "the parameter `{}` with several bounds",
                    t.name
                )));
            }
            picked.push((t.name.clone(), one.clone()));
        }
        // whether it is a type that Rust chose, or belongs to one
        let is = |x: &str| picked.iter().any(|(p, _)| p == x);
        let belongs = |x: &str| x == "Self0" || is(x.split("::").next().unwrap());
        let mut owned = vec![];
        for a in &function.args {
            let Arg::Plain(p) = a else {
                return Err(no("a parameter that Rust calls".into()));
            };
            let ok = match &p.form {
                Form::WholeRef { proverb, key, .. } => {
                    key.is_none() && (proverb == "Self0" || is(proverb))
                }
                Form::Whole { proverb, .. } => {
                    owned.push(proverb.clone());
                    belongs(proverb)
                }
                Form::Text { exclusive, .. } => !exclusive,
                Form::Scalar(..) | Form::Char | Form::Float(_) | Form::Wide(_) => true,
                Form::Own { .. } => true,
                _ => false,
            };
            if !ok {
                return Err(no(format!("the parameter `{}`", p.name)));
            }
        }
        for t in &mut function.types {
            t.loses = owned.contains(&t.name);
        }
        if !gives(&function.ret, &belongs) {
            return Err(no("a result that Rust can't take yet".into()));
        }
        for (_, one) in &picked {
            let of = self.bounding.borrow()[one];
            self.trait_read(one, of, true).map_err(no)?;
        }
        let args = self.bounding.borrow()[of].args;
        let args = GenericArgs::for_item(tcx, id, |p, _| {
            let known = args.get(p.index as usize);
            known.unwrap_or_else(|| tcx.mk_param_from_def(p))
        });
        let sig = tcx.fn_sig(id).instantiate(tcx, args).skip_norm_wip();
        let sig = tcx.erase_and_anonymize_regions(tcx.liberate_late_bound_regions(id, sig));
        let show = |t: Ty<'tcx>| crate::named!(t.to_string());
        let inputs = sig.inputs().iter().enumerate();
        let inputs: Vec<_> = inputs
            .map(|(i, t)| match i == 0 && function.method {
                true => format!("self: {}", show(*t)),
                false => format!("a{i}: {}", show(*t)),
            })
            .collect();
        let types = function
            .types
            .iter()
            .map(|t| format!("{}: {}", t.name, t.traits[0].1));
        let types: Vec<_> = types.collect();
        let header = format!(
            "fn {}{}({}) -> {}",
            tcx.item_ident(id),
            crate::form::applied("", &types),
            inputs.join(", "),
            show(sig.output())
        );
        Ok(Member {
            function,
            header,
            picked,
        })
    }

    /// What the traits in bounds are implemented for.
    fn implementations(&mut self) {
        let tcx = self.tcx;
        let c = &tcx.types;
        let plain = [
            c.bool, c.char, c.unit, c.u8, c.u16, c.u32, c.u64, c.usize, c.i8, c.i16, c.i32, c.i64,
            c.isize, c.f32, c.f64,
        ];
        let handles: HashSet<String> = self.facts.handles.iter().map(|h| h.name.clone()).collect();
        let mut types: Vec<(Ty<'tcx>, String)> = vec![];
        for t in plain {
            if let Ok(form) = self.form(t) {
                types.push((t, form.proverb()));
            }
        }
        let named = self
            .named
            .iter()
            // one with type parameters is among the generic types below
            .filter(|(t, name)| handles.contains(*name) && !t.has_param());
        types.extend(named.map(|(t, name)| (*t, name.clone())));
        let mut generic: Vec<_> = self.generic.clone().into_iter().collect();
        types.sort_by(|a, b| a.1.cmp(&b.1));
        generic.sort_by(|a, b| a.1.cmp(&b.1));
        let mut done = BTreeSet::new();
        // what the traits say of the types that belong to them
        let mut said = self.equal.borrow().clone();
        // an implementation may have a bound by one more trait
        loop {
            // which a trait that is done may have to say now
            if *self.equal.borrow() != said {
                said = self.equal.borrow().clone();
                self.facts.implement.clear();
                self.facts.bounds.clear();
                done.clear();
            }
            let all = self.bounding.borrow().clone();
            let Some((name, of)) = all.into_iter().find(|(name, _)| !done.contains(name)) else {
                // the types that belong to one of Rust's own types aren't told yet
                let Facts {
                    implement, members, ..
                } = &mut self.facts;
                implement.retain(|(of, ..)| members.get(of).is_none_or(|m| m.parts.is_empty()));
                let all: Vec<_> = self.open.borrow().clone().into_iter().collect();
                let equal = said.len();
                for (name, id) in all {
                    self.open_implementations(&name, id, &types, &generic, &handles);
                }
                // their bounds may name more
                let more = self
                    .bounding
                    .borrow()
                    .keys()
                    .any(|name| !done.contains(name));
                if more || self.equal.borrow().len() != equal || *self.equal.borrow() != said {
                    self.facts.implement.clear();
                    self.facts.bounds.clear();
                    done.clear();
                    said = self.equal.borrow().clone();
                    continue;
                }
                return;
            };
            done.insert(name.clone());
            let belongs: Vec<_> = (said.get(&name).cloned().unwrap_or_default())
                .into_iter()
                .collect();
            let own = belongs.iter().map(|(name, _)| name.clone()).collect();
            self.facts.bounds.push((name.clone(), 0, own));
            let parts = self.parts.borrow().get(&name).cloned().unwrap_or_default();
            if belongs.is_empty() {
                let _ = self.trait_members(&name, of);
            }
            let at = |t: Ty<'tcx>| {
                tcx.mk_args_from_iter(of.args.iter().map(|a| match a.as_type() {
                    Some(x) if x.is_param(0) => t.into(),
                    _ => a,
                }))
            };
            for (t, shown) in &types {
                let (t, keys) = self.for_each_lifetime(*t);
                // Rust may run an implementation whenever it likes, and nothing
                // says yet that what a value borrows is still there
                if !keys.is_empty() {
                    continue;
                }
                let (infcx, env) = tcx
                    .infer_ctxt()
                    .build_with_typing_env(ty::TypingEnv::fully_monomorphized());
                if infcx
                    .type_implements_trait(of.def_id, at(t), env)
                    .must_apply_modulo_regions()
                    && parts.iter().all(|c| self.holds(self.for_self(*c, t)))
                {
                    let shown = crate::form::applied(shown, &keys);
                    self.env = ty::ParamEnv::empty();
                    if let Some(belongs) = self.belonging(&belongs, at(t)) {
                        let one = (name.clone(), keys, vec![], shown, belongs);
                        self.facts.implement.push(one);
                    }
                }
            }
            let before = self.facts.implement.len();
            for (id, shown) in &generic {
                let (t, keys) = self.for_each_lifetime(self.identity(*id));
                let ty::Adt(_, args) = t.kind() else {
                    continue;
                };
                if !handles.contains(shown) || !keys.is_empty() {
                    continue;
                }
                let params: Vec<_> = (args.types())
                    .filter_map(|x| match x.kind() {
                        ty::Param(p) => Some((x, p.name)),
                        _ => None,
                    })
                    .collect();
                // with a default for each, it is one of `types`
                if params.is_empty() {
                    continue;
                }
                for (mut clauses, known) in self.headers(of.def_id, t, at(t), keys.len()) {
                    let plain = self.assume(t, &self.sized());
                    // what it asks of `GzEncoder<W>` is asked of `W`
                    self.env = plain;
                    let Some(all) = self.all_asked(clauses, 0) else {
                        continue;
                    };
                    let of = ty::TraitRef::new_from_args(tcx, of.def_id, at(t));
                    let seed = (!belongs.is_empty()).then_some(of);
                    let (all, more) = self.opened(t, all, seed);
                    clauses = all;
                    if self.closures(&clauses).is_err() {
                        continue;
                    }
                    // `Item = char` of a `Vec<T>` says that `T` is `char`. The type
                    // has an `Item` only where the implementation applies
                    let asks = ty::elaborate::elaborate(tcx, clauses.iter().copied());
                    let asks: Vec<_> = asks.collect();
                    self.env = ty::ParamEnv::new(tcx, asks);
                    let known = self.parts_of(&parts, t, known, &mut clauses);
                    self.env = plain;
                    let Some(known) = known else {
                        continue;
                    };
                    let mut names = vec![];
                    for (x, name) in &params {
                        names.push(match known.get(&GenericArg::from(*x)) {
                            Some(is) => match self.form(is.expect_ty()) {
                                Ok(form) => form.proverb(),
                                Err(_) => break,
                            },
                            None => name.to_string(),
                        });
                    }
                    if names.len() != params.len() {
                        continue;
                    }
                    let open = |x: &Ty<'tcx>| !known.contains_key(&GenericArg::from(*x));
                    // `I_Item` is `char` where the trait asks for that
                    let more: Vec<_> = more.into_iter().filter(|x| open(x)).collect();
                    self.more = more.clone();
                    let asked: Answer<Vec<_>> = (params.iter())
                        .zip(&self.declared[id])
                        .filter(|((x, _), _)| open(x))
                        .map(|((x, name), own)| {
                            let mut one = self.bounds(&clauses, *x, name.as_str(), true)?;
                            // a `UTerm` is `Copy` in Rust only, and so is a `UInt<UTerm, B1>`
                            let copy = ty::TraitRef::new(tcx, of.def_id, [*x]);
                            if tcx.lang_items().copy_trait() == Some(of.def_id)
                                && let Some(copies) = self.bound(copy, *x)
                            {
                                one.copy = false;
                                one.traits.push(copies);
                            }
                            // and what the type asks itself
                            one.and(own);
                            Ok(one)
                        })
                        .chain(
                            more.iter()
                                .map(|x| self.bounds(&clauses, *x, &x.to_string(), true)),
                        )
                        .collect();
                    self.env = self.env_with(t, &more, &clauses);
                    let belongs = self.belonging(&belongs, of.args);
                    self.env = plain;
                    self.more = vec![];
                    // Proverb doesn't find such an implementation in generic code yet, and
                    // the methods are generic code
                    let has_methods = self.facts.members.contains_key(&name);
                    if !more.is_empty() && has_methods {
                        continue;
                    }
                    if let (Ok(asked), Some(belongs)) = (asked, belongs) {
                        let names: Vec<_> = keys.iter().cloned().chain(names).collect();
                        let shown = crate::form::applied(shown, &names);
                        let one = (name.clone(), keys.clone(), asked, shown, belongs);
                        self.facts.implement.push(one);
                    }
                }
            }
            let generic_too: BTreeSet<_> = (self.facts.implement[before..].iter())
                .map(|x| x.3.split('<').next().unwrap_or(&x.3).to_string())
                .collect();
            // what follows from arithmetic in types, as `U64: IsLess<U256>`, is said of
            // the types that need it
            for (shown, t) in self.within.clone() {
                if generic_too.contains(shown.split('<').next().unwrap_or(&shown)) {
                    continue;
                }
                let (infcx, env) = tcx
                    .infer_ctxt()
                    .build_with_typing_env(ty::TypingEnv::fully_monomorphized());
                if infcx
                    .type_implements_trait(of.def_id, at(t), env)
                    .must_apply_modulo_regions()
                    && parts.iter().all(|c| self.holds(self.for_self(*c, t)))
                {
                    self.env = ty::ParamEnv::empty();
                    if let Some(belongs) = self.belonging(&belongs, at(t)) {
                        let one = (name.clone(), vec![], vec![], shown, belongs);
                        self.facts.implement.push(one);
                    }
                }
            }
        }
    }

    /// The types that belong to a trait for some type, in Proverb. `None` if one of
    /// them has no form.
    fn belonging(
        &mut self,
        names: &[(String, DefId)],
        args: GenericArgs<'tcx>,
    ) -> Option<Vec<(String, String)>> {
        let tcx = self.tcx;
        let mut out = vec![];
        for (name, id) in names {
            let t = Ty::new_projection(tcx, ty::IsRigid::No, *id, args);
            let t = tcx
                .try_normalize_erasing_regions(self.env(), ty::Unnormalized::new(t))
                .ok()
                .filter(|t| !t.has_aliases())?;
            // what it borrows would have to be a type parameter of the implementation
            if free(t).next().is_some() {
                return None;
            }
            let form = self.form(t).ok()?;
            if matches!(
                form,
                Form::Text { .. } | Form::Lent { .. } | Form::WholeRef { .. }
            ) {
                return None;
            }
            out.push((name.clone(), form.proverb()));
        }
        Some(out)
    }

    /// What a trait with a type parameter is implemented for: `Sum<u32>` for `u32`.
    fn open_implementations(
        &mut self,
        name: &str,
        id: DefId,
        types: &[(Ty<'tcx>, String)],
        generic: &[(DefId, String)],
        handles: &HashSet<String>,
    ) {
        let tcx = self.tcx;
        let many = tcx.generics_of(id).own_params.len() - 1;
        self.facts.bounds.push((name.to_string(), many, vec![]));
        let whole: Vec<_> = (generic.iter())
            .filter(|(_, shown)| handles.contains(shown))
            .map(|(id, shown)| (self.identity(*id), shown.clone(), Some(*id)))
            .collect();
        let all = types.iter().map(|(t, shown)| (*t, shown.clone(), None));
        let all: Vec<_> = all.chain(whole).collect();
        let mut made = BTreeSet::new();
        for imp in tcx.all_impls(id) {
            let header = tcx.impl_trait_header(imp);
            let found = header.trait_ref.instantiate_identity().skip_norm_wip();
            if header.polarity != ty::ImplPolarity::Positive
                || matches!(found.self_ty().kind(), ty::Param(_))
            {
                continue;
            }
            for (t, shown, of) in &all {
                let mut to = HashMap::new();
                if free(*t).next().is_some() || !same(found.self_ty(), *t, &mut to) {
                    continue;
                }
                let own = ty::GenericArgs::identity_for_item(tcx, imp);
                let own = own.iter().map(|a| to.get(&a).copied().unwrap_or(a));
                let own = tcx.mk_args_from_iter(own);
                let has = header.trait_ref.instantiate(tcx, own).skip_norm_wip();
                if free(has.args).any(|_| true) {
                    continue;
                }
                let clauses = tcx.clauses_of(imp).instantiate(tcx, own).into_iter();
                let clauses: Vec<_> = clauses.map(|c| c.0.skip_norm_wip()).collect();
                if clauses.iter().any(|c| self.others(*c))
                    || (has.args.types().flat_map(|t| t.walk()))
                        .filter_map(|x| x.as_type())
                        .any(|x| matches!(x.kind(), ty::Param(p) if p.index < OWN))
                {
                    continue;
                }
                self.env = self.assume(*t, &self.sized());
                let given: Answer<Vec<_>> = (has.args.types().skip(1))
                    .map(|x| {
                        let form = self.form(x)?;
                        match needs_value(&form) || matches!(form, Form::Text { .. }) {
                            true => Err("a borrow".to_string()),
                            false => Ok(form.proverb()),
                        }
                    })
                    .collect();
                let Ok(given) = given else { continue };
                let name = crate::form::applied(name, &given);
                let Some(of) = of else {
                    if clauses.iter().all(|c| self.holds(*c))
                        && made.insert((name.clone(), shown.clone()))
                    {
                        let one = (name, vec![], vec![], shown.clone(), vec![]);
                        self.facts.implement.push(one);
                    }
                    continue;
                };
                let Some(clauses) = self.all_asked(clauses, 0) else {
                    continue;
                };
                let (clauses, more) = self.opened(*t, clauses, None);
                let ty::Adt(_, args) = t.kind() else { continue };
                let params: Vec<_> = (args.types())
                    .filter(|x| matches!(x.kind(), ty::Param(_)))
                    .collect();
                if !more.is_empty() || params.is_empty() || self.closures(&clauses).is_err() {
                    continue;
                }
                let asked: Answer<Vec<_>> = (params.iter())
                    .zip(&self.declared[of])
                    .map(|(x, own)| {
                        let mut one = self.bounds(&clauses, *x, &x.to_string(), true)?;
                        one.and(own);
                        Ok(one)
                    })
                    .collect();
                let names: Vec<_> = params.iter().map(|x| x.to_string()).collect();
                let shown = crate::form::applied(shown, &names);
                if let Ok(asked) = asked
                    && made.insert((name.clone(), shown.clone()))
                {
                    let one = (name, vec![], asked, shown, vec![]);
                    self.facts.implement.push(one);
                }
            }
        }
    }

    /// Whether a type has a trait whatever the type parameters are, as what a trait
    /// asks of its `Self`.
    fn known(&self, c: ty::Clause<'tcx>) -> bool {
        let ty::ClauseKind::Trait(of) = c.kind().skip_binder() else {
            return false;
        };
        let (infcx, env) = self
            .tcx
            .infer_ctxt()
            .build_with_typing_env(self.bare.unwrap_or(self.env()));
        infcx
            .type_implements_trait(of.def_id(), self.still(of.trait_ref.args), env)
            .must_apply_modulo_regions()
    }

    /// The bounds on a type parameter, if Proverb has each of them: with `traits`
    /// also those by Rust's own traits.
    fn bounds(
        &self,
        clauses: &[ty::Clause<'tcx>],
        me: Ty<'tcx>,
        name: &str,
        traits: bool,
    ) -> Answer<TypeParam> {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        let mut out = TypeParam::new(name);
        // `I::Item: Into<Str>`, which is a part of the bound by `IntoIterator`
        let parts: Vec<_> = (clauses.iter().copied())
            .filter(|c| traits && part(tcx, *c).is_some_and(|(of, _)| of.self_ty() == me))
            .filter(|c| !self.known(*c))
            .collect();
        for c in clauses {
            if parts.contains(c) {
                continue;
            }
            match c.kind().skip_binder() {
                ty::ClauseKind::Trait(of)
                    if of
                        .trait_ref
                        .args
                        .types()
                        .any(|t| t.walk().any(|x| x.as_type() == Some(me))) =>
                {
                    let id = of.def_id();
                    let plain = of.self_ty() == me;
                    // `F: Fn(T)` asks nothing of `T`
                    if !plain && tcx.is_fn_trait(id) {
                        continue;
                    }
                    // and `S: Sum<T>` is a bound of `S`
                    let param = |t: Ty<'tcx>| matches!(t.kind(), ty::Param(p) if p.index >= OWN);
                    if !plain
                        && matches!(of.self_ty().kind(), ty::Param(_))
                        && of.trait_ref.args.types().skip(1).all(param)
                    {
                        continue;
                    }
                    if plain && traits && tcx.is_fn_trait(id) {
                        let shape = self.shape(clauses, c);
                        let known = shape.and_then(|shape| self.called.get(&shape));
                        out.traits
                            .push(known.ok_or("a closure of an unknown type")?.clone());
                        continue;
                    }
                    if self.known(*c) {
                        continue;
                    }
                    if plain
                        && (lang.sized_trait() == Some(id)
                            || lang.meta_sized_trait() == Some(id)
                            || lang.pointee_sized_trait() == Some(id))
                    {
                        continue;
                    }
                    if plain && lang.unpin_trait() == Some(id) {
                        out.unpin = true;
                        continue;
                    }
                    if plain
                        && (tcx.is_diagnostic_item(sym::Send, id) || lang.sync_trait() == Some(id))
                    {
                        out.send = true;
                    } else if plain
                        && (lang.copy_trait() == Some(id)
                            || lang.clone_trait() == Some(id) && out.copy)
                    {
                        out.copy = true;
                    } else if traits && let Some(one) = self.bound_with(of.trait_ref, me, &parts) {
                        if !out.traits.contains(&one) {
                            out.traits.push(one);
                        }
                        // what it asks itself, `PartialEq` for `Eq`
                        let of = ty::Binder::dummy(of.trait_ref);
                        for above in ty::elaborate::supertraits(tcx, of).skip(1) {
                            let above = above.skip_binder();
                            out.send |= tcx.is_diagnostic_item(sym::Send, above.def_id)
                                || lang.sync_trait() == Some(above.def_id);
                            if tcx.trait_is_auto(above.def_id)
                                || self.sized().contains(&Some(above.def_id))
                            {
                                continue;
                            }
                            if let Some(one) = self.bound(above, me)
                                && !out.traits.contains(&one)
                            {
                                out.traits.push(one);
                            }
                        }
                    } else {
                        return Err(format!("the bound `{name}: {}`", tcx.item_name(id)));
                    }
                }
                // the result of a closure, which `shape` reads
                ty::ClauseKind::Projection(p)
                    if traits && Some(p.def_id()) == lang.fn_once_output() => {}
                ty::ClauseKind::Projection(p)
                    if p.projection_term.args.types().any(|t| t == me) =>
                {
                    return Err(format!("a bound on a type that belongs to `{name}`"));
                }
                ty::ClauseKind::TypeOutlives(o) if o.0 == me => {
                    if !o.1.is_static() {
                        return Err(format!("`{name}` has to outlive a lifetime"));
                    }
                    out.closed = true;
                }
                _ => {}
            }
        }
        let bound = |c: &ty::Clause<'tcx>| {
            let (of, _) = part(tcx, *c).expect("a part");
            clauses.iter().any(|c| {
                c.as_trait_clause()
                    .is_some_and(|c| c.skip_binder().trait_ref == of)
            })
        };
        if !parts.iter().all(bound) {
            return Err(format!("a bound on a type that belongs to `{name}`"));
        }
        // `I: ParallelIterator<Item = T>` says more than `I: ParallelIterator`
        let all = out.traits.clone();
        out.traits.retain(|(one, _)| {
            !all.iter().any(|(x, _)| {
                x.strip_prefix(one.as_str())
                    .is_some_and(|x| x.starts_with('<'))
            })
        });
        Ok(out)
    }

    /// `HashMap<String, u32>` is `HashMap_String_u32`, unless the program names it.
    fn short(&self, t: Ty<'tcx>) -> String {
        match t.kind() {
            ty::Adt(def, args) => {
                let mut out = self.tcx.item_name(def.did()).to_string();
                for x in self.shown_args(def.did(), *args) {
                    if matches!(x.kind(), ty::Param(p) if p.index >= OWN) {
                        continue;
                    }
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
            ty::Param(p) => Form::Whole {
                proverb: p.name.to_string(),
                rust: p.name.to_string(),
                keys: vec![],
            },
            ty::Alias(_, a)
                if self.projects
                    && let ty::AliasTyKind::Projection { def_id } = a.kind
                    && a.args.len() == 1
                    && let Some(ty::Param(p)) = a.args[0].as_type().map(|t| t.kind()) =>
            {
                Form::Whole {
                    proverb: format!("{}::{}", p.name, self.tcx.item_name(def_id)),
                    rust: self.rust(t),
                    keys: vec![],
                }
            }
            ty::Ref(r, x, m) if self.is_whole(*x) => {
                let (of, slice) = match x.kind() {
                    ty::Slice(of) => (*of, true),
                    _ => (*x, false),
                };
                let (proverb, keys) = match self.form(of)? {
                    Form::Whole { proverb, keys, .. } => (proverb, keys),
                    _ => return Err(format!("the type `{t}`")),
                };
                let mutable = if m.is_mut() { "mut " } else { "" };
                Form::WholeRef {
                    proverb: match slice {
                        true => format!("[{proverb}]"),
                        false => proverb,
                    },
                    rust: format!("&'static {mutable}{}", self.rust(*x)),
                    keys,
                    key: self.key(*r),
                    exclusive: m.is_mut(),
                }
            }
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
                // values that both languages write with the same bytes
                ty::Slice(e) => match self.form(*e)? {
                    of @ (Form::Own { .. } | Form::Float(_) | Form::Char | Form::Scalar(..)) => {
                        let mutable = if m.is_mut() { "mut " } else { "" };
                        Form::WholeRef {
                            proverb: format!("[{}]", of.proverb()),
                            rust: format!("&'static {mutable}{}", self.rust(*x)),
                            keys: of.keys(),
                            key: self.key(*r),
                            exclusive: m.is_mut(),
                        }
                    }
                    _ => return Err(format!("the type `{t}`")),
                },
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
                if self.is_whole(t) {
                    match self.applied(t) {
                        // an instance that Proverb can't write has a name of its own
                        Err(_) if !t.has_non_region_param() => {}
                        form => return form,
                    }
                }
                if let Some(mirror) = self.mirror(t) {
                    return Ok(mirror);
                }
                if !self.named.contains_key(&self.plain(t)) && grows(self.tcx, t) {
                    return Err(format!(
                        "the type `{t}`, whose methods may give deeper ones"
                    ));
                }
                let mut keys = Vec::new();
                for r in free(t) {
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

    /// Whether a type is generic in Proverb, a type parameter, or a slice of one.
    fn is_whole(&self, t: Ty<'tcx>) -> bool {
        match t.kind() {
            ty::Param(_) => true,
            ty::Slice(x) => self.is_whole(*x),
            ty::Adt(def, _) => {
                let usual = [sym::Option, sym::Result];
                !usual
                    .iter()
                    .any(|u| self.tcx.is_diagnostic_item(*u, def.did()))
                    && (t.has_non_region_param()
                        || self.generic.contains_key(&def.did())
                            // one that had a name before its type was known to be generic
                            && !self.named.contains_key(&self.plain(t)))
            }
            _ => false,
        }
    }

    /// A generic type at its arguments.
    fn applied(&mut self, t: Ty<'tcx>) -> Answer<Form> {
        let ty::Adt(def, args) = t.kind() else {
            return Err(format!("the type `{t}`"));
        };
        let name = self.generic(def.did(), None)?;
        let defaults = self.identity(def.did());
        let ty::Adt(_, own) = defaults.kind() else {
            return Err(format!("the type `{t}`"));
        };
        let (mut keys, mut inner, mut shown) = (vec![], vec![], vec![]);
        let declared = self.declared.get(&def.did()).cloned().unwrap_or_default();
        for (x, own) in args.iter().zip(own.iter()) {
            if let Some(r) = x.as_region() {
                let key = self.key(r);
                keys.push(key.ok_or_else(|| format!("the lifetime `{r}` in `{t}`"))?);
            } else if let Some(x) = x.as_type() {
                let own = own.as_type().expect("a type stands for a type");
                if !matches!(own.kind(), ty::Param(p) if p.index >= OWN) {
                    // `HashMap` without its hasher is the one with the usual hasher
                    if !own.has_non_region_param() && self.plain(x) != self.plain(own) {
                        return Err(format!("the type `{t}`, with another `{x}` than usual"));
                    }
                    continue;
                }
                let form = self.form(x)?;
                // what borrows has no bound by a trait of Rust yet
                // (`implementations`)
                let bound = declared.iter().find(|p| own.to_string() == p.name);
                if bound.is_some_and(|p| !p.traits.is_empty()) && !form.keys().is_empty() {
                    return Err(format!("the type `{t}`, with a bound on what borrows"));
                }
                match form {
                    Form::Whole {
                        proverb,
                        keys: inside,
                        ..
                    } => {
                        if bound.is_some_and(|p| !p.traits.is_empty()) && closed(x) {
                            self.within.insert(proverb.clone(), x);
                        }
                        shown.push(proverb);
                        inner.extend(inside);
                    }
                    of @ (Form::Scalar(..)
                    | Form::Char
                    | Form::Float(_)
                    | Form::Unit
                    | Form::Own { .. }) => {
                        inner.extend(of.keys());
                        shown.push(of.proverb());
                    }
                    _ => return Err(format!("the type `{t}`")),
                }
            }
        }
        let all = [keys.clone(), shown].concat();
        keys.extend(inner);
        Ok(Form::Whole {
            proverb: crate::form::applied(&name, &all),
            rust: self.rust(t),
            keys,
        })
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
            || t.has_non_region_param()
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
        // `Option` is one that Proverb has, so it gets no type of its own
        let mut usual = [sym::Option, sym::Result].iter();
        if usual.any(|x| self.tcx.is_diagnostic_item(*x, def.did())) {
            return Some(Form::Unit);
        }
        // `4..9` is a value of Proverb's own `Range`
        if self.tcx.lang_items().range_struct() == Some(def.did()) {
            let of = variants[0].fields[0].1.proverb();
            return Some(Form::Mirror {
                name: format!("std::range::Range<{of}>"),
                rust: self.rust(t),
                variants,
                is_enum: false,
                copy: false,
            });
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
        ty::TypingEnv::new(self.env, ty::TypingEnv::fully_monomorphized().typing_mode())
    }

    fn sized(&self) -> [Option<DefId>; 3] {
        let lang = self.tcx.lang_items();
        [
            lang.sized_trait(),
            lang.meta_sized_trait(),
            lang.pointee_sized_trait(),
        ]
    }

    /// That each type parameter in `t` has these traits.
    fn assume(&self, t: Ty<'tcx>, traits: &[Option<DefId>]) -> ty::ParamEnv<'tcx> {
        let tcx = self.tcx;
        let params = t
            .walk()
            .filter_map(|x| x.as_type())
            .filter(|x| matches!(x.kind(), ty::Param(_)));
        let clauses = params.flat_map(|x| {
            let of = traits.iter().flatten();
            of.map(move |of| ty::TraitRef::new(tcx, *of, [x]).upcast(tcx))
        });
        let clauses: Vec<ty::Clause<'tcx>> = clauses.collect();
        ty::ParamEnv::new(tcx, clauses)
    }

    fn implements(&self, of: DefId, t: Ty<'tcx>) -> bool {
        let args = self
            .tcx
            .generics_of(of)
            .own_params
            .iter()
            .map(|_| GenericArg::from(t));
        let args = self.tcx.mk_args_from_iter(args);
        let (infcx, env) = self.tcx.infer_ctxt().build_with_typing_env(self.env());
        infcx
            .type_implements_trait(of, args, env)
            .must_apply_modulo_regions()
            && self.for_its_lifetimes(of, args)
    }

    /// Whether an implementation for a generic type with lifetimes asks nothing of
    /// these that the type itself doesn't say: `Values<'a, T>` says that `T: 'a`.
    fn for_its_lifetimes(&self, of: DefId, args: GenericArgs<'tcx>) -> bool {
        !args.has_non_region_param() || self.has_trait(of, args, args.types().collect())
    }

    /// Whether a type has a trait, with what it asks of lifetimes. That these
    /// types are in order is taken for granted.
    fn has_trait(&self, of: DefId, args: GenericArgs<'tcx>, known: Vec<Ty<'tcx>>) -> bool {
        let tcx = self.tcx;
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
            .resolve_regions(rustc_hir::def_id::CRATE_DEF_ID, env, known)
            .is_empty()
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
        let sized = self.sized();
        self.env = self.assume(t, &sized);
        self.keys.clear();
        for r in free(t) {
            of += 1;
            self.keys.push((r, letter(of)));
        }
        let own_keys = self.keys.clone();
        let is_mirror = self.mirror(t);
        let name = self.name(t, None);
        let types = self.declared.get(&def.did()).cloned().unwrap_or_default();
        self.on = types.clone();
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
        let usual = [(sym::Default, "default"), (sym::IntoIterator, "into_iter")]
            .into_iter()
            .filter(|(_, method)| self.calls(method))
            .filter_map(|(of, _)| self.tcx.get_diagnostic_item(of))
            .collect::<Vec<_>>();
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
            let has = infcx
                .type_implements_trait(of, whole(self.plain(t)), env)
                .must_apply_modulo_regions()
                && self.for_its_lifetimes(of, whole(t));
            let with = ty::TraitRef::new_from_args(tcx, of, whole(t));
            let plain = self.env;
            if !has {
                let Some(asked) = self.asked_of(with, 0) else {
                    continue;
                };
                self.bare = Some(self.env());
                let (asked, more) = self.opened(t, asked, Some(with));
                self.env = self.env_with(t, &more, &asked);
                self.with = Some((with, asked));
                self.more = more;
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
            self.env = plain;
            self.bare = None;
            self.with = None;
            self.more = vec![];
        }
        if self.asked("from") && !functions.iter().any(|f: &Function| f.name == "from") {
            functions.extend(self.conversions(t, &own_keys));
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
            // a `for` loop calls `next` without its name
            let wanted = self.calls(method) || method == "next";
            if !wanted || functions.iter().any(|f: &Function| f.name == method) {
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
        let room = match t.has_non_region_param() {
            true => None,
            false => match self.room(t) {
                Ok(room) => Some(room),
                Err(_) => return,
            },
        };
        let whole = self.plain(t);
        if room.is_none() {
            // A program's type is `Send` and `Sync` in Rust, and the bridge
            // asks for it where it matters.
            let send = self.tcx.get_diagnostic_item(sym::Send);
            self.env = self.assume(
                t,
                &[
                    sized.to_vec(),
                    vec![send, self.tcx.lang_items().sync_trait()],
                ]
                .concat(),
            );
        }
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
            types,
            functions,
        });
        self.env = ty::ParamEnv::empty();
        self.on = vec![];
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
        self.has_trait(of, args, vec![])
    }

    /// Called by the program, or by a name with the type of an instance added.
    fn asked(&self, name: &str) -> bool {
        self.calls(name)
            || self.used.called.iter().any(|c| {
                c.strip_prefix(name)
                    .is_some_and(|rest| rest.starts_with('_'))
            })
    }

    /// `BigUint::from(12)`, for each type that there is a `From` of: one function for
    /// every `T: Into<BigUint>`. Text that is lent is no value in Proverb, so a type
    /// that is made from text has that as `from`, and the other as `from_value`.
    fn conversions(&mut self, t: Ty<'tcx>, keys: &[(ty::Region<'tcx>, String)]) -> Vec<Function> {
        let tcx = self.tcx;
        let Some(from) = tcx.get_diagnostic_item(sym::From) else {
            return vec![];
        };
        // in the crate that the compiler makes, and again in what the bridge prints
        let root = rustc_hir::def_id::CRATE_DEF_ID.to_def_id();
        let all = tcx.module_children_local(rustc_hir::def_id::CRATE_DEF_ID);
        let id = all
            .iter()
            .find(|c| c.ident.name.as_str() == "from_value")
            .and_then(|c| c.res.opt_def_id());
        let Some(id) = id.filter(|id| tcx.opt_parent(*id) == Some(root)) else {
            return vec![];
        };
        let text = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.str_);
        let (mut of_text, mut of_value) = (false, false);
        for imp in tcx.all_impls(from) {
            let header = tcx.impl_trait_header(imp).trait_ref;
            let header = header.instantiate_identity().skip_norm_wip();
            if matches!(header.self_ty().kind(), ty::Param(_))
                || !same(header.self_ty(), t, &mut HashMap::new())
            {
                continue;
            }
            let by = self.plain(header.args.type_at(1));
            match by == text {
                true => of_text = true,
                // `impl<T> From<!> for T` and what has no form give nothing
                false => of_value |= !by.is_never(),
            }
        }
        let mut out = vec![];
        if of_text && self.calls("from") {
            self.keys = keys.to_vec();
            out.extend(self.function(id, tcx.mk_args(&[t.into(), text.into()]), "from", None));
        }
        let name = if out.is_empty() { "from" } else { "from_value" };
        if of_value && self.calls(name) {
            self.keys = keys.to_vec();
            out.extend(self.function(id, tcx.mk_args(&[t.into()]), name, None));
        }
        out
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
            Form::Whole {
                proverb,
                rust,
                keys,
            } => Form::WholeRef {
                proverb,
                rust: format!("&'static {}{rust}", if lent { "mut " } else { "" }),
                keys,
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
                next: false,
                enters: false,
                waits: true,
                name: method.into(),
                rust: path,
                args,
                ret,
                method: true,
                check: with_types(&check, &self.on),
                needs,
                types: vec![],
                on: vec![],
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
                let found = self.form(item).and_then(|x| match needs_value(&x) {
                    true => Err("`'static` in a value".into()),
                    false => Ok(x),
                });
                let item = match found {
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
            // `std::iter::Iterator` asks that an item can be let go of without more
            next: method == "next" && !self.plain(out).needs_drop(tcx, self.env()),
            enters: false,
            waits: false,
            name: method.into(),
            rust: path,
            args,
            ret,
            method: true,
            check: with_types(&check, &self.on),
            needs: None,
            types: vec![],
            on: vec![],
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
            let unknown = found
                .walk()
                .filter_map(|x| x.as_type())
                .any(|x| matches!(x.kind(), ty::Param(p) if p.index < OWN));
            return (!unknown && !found.has_aliases()).then_some(found);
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
        let keys = self.keys.clone();
        let found = self.instances_by(id, around, name, on, None);
        let (Err(why), Some(t)) = (&found, on) else {
            return found;
        };
        if why.ends_with(UNTRUE) {
            return found;
        }
        // `chain` and `zip` take anything that can become an iterator. Proverb
        // can't say what becomes of it, so they take another of the same type.
        let before = std::mem::replace(&mut self.keys, keys);
        let other = self.instances_by(id, around, name, on, Some(t));
        if other.is_err() {
            self.keys = before;
            return found;
        }
        other
    }

    fn instances_by(
        &mut self,
        id: DefId,
        around: GenericArgs<'tcx>,
        name: &str,
        on: Option<Ty<'tcx>>,
        like: Option<Ty<'tcx>>,
    ) -> Answer<Vec<Function>> {
        let tcx = self.tcx;
        let keys = self.keys.clone();
        let lent = self.instances_with(id, around, name, on, like, true);
        let calls = || {
            let mut all = tcx.clauses_of(id).instantiate_identity(tcx).into_iter();
            all.any(|(c, _)| {
                let of = c.skip_norm_wip().as_trait_clause();
                of.is_some_and(|of| tcx.is_fn_trait(of.def_id()))
            })
        };
        if lent.is_ok() || !calls() {
            return lent;
        }
        // a closure that can't be lent may still cross as a value
        let before = std::mem::replace(&mut self.keys, keys);
        let kept = self.instances_with(id, around, name, on, like, false);
        if kept.is_err() {
            self.keys = before;
            return lent;
        }
        kept
    }

    /// With `t` for each type parameter of a function for which it will do. The
    /// parameter has to have a bound that says more than `Sized` or `Send`.
    fn like(&self, id: DefId, whole: GenericArgs<'tcx>, t: Ty<'tcx>) -> Option<GenericArgs<'tcx>> {
        let tcx = self.tcx;
        let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(self.env());
        // a `LocalSet` runs any future, and is one only to wait for its tasks
        let futures = [
            tcx.lang_items().future_trait(),
            tcx.get_diagnostic_item(sym::IntoFuture),
        ];
        let mut found = None;
        for p in &tcx.generics_of(id).own_params {
            let args = found.unwrap_or(whole);
            if !args[p.index as usize]
                .as_type()
                .is_some_and(|x| x.is_param(p.index))
            {
                continue;
            }
            let with = args.iter().map(|a| match a.as_type() {
                Some(x) => put(tcx, x, p.index, t).into(),
                None => a,
            });
            let with = tcx.mk_args_from_iter(with);
            let clauses = tcx.clauses_of(id).instantiate(tcx, args).into_iter();
            let asks: Vec<_> = clauses
                .filter_map(|(c, _)| c.skip_norm_wip().as_trait_clause())
                .map(|c| c.skip_binder().trait_ref)
                .filter(|of| of.self_ty().is_param(p.index))
                .filter(|of| {
                    !self.sized().contains(&Some(of.def_id)) && !tcx.trait_is_auto(of.def_id)
                })
                .collect();
            let does = asks.iter().all(|of| {
                of.args.len() == 1
                    && !futures.contains(&Some(of.def_id))
                    && infcx
                        .type_implements_trait(of.def_id, [self.plain(t)], env)
                        .must_apply_modulo_regions()
            });
            // `Self: ParallelIterator<Item = &'a T>` decides what `T` is
            let mut all = tcx.clauses_of(id).instantiate(tcx, args).into_iter();
            let decided = all.any(|(c, _)| {
                let of = c.skip_norm_wip().as_projection_clause();
                let term = of.and_then(|of| of.skip_binder().term.as_type());
                term.is_some_and(|t| {
                    t.walk()
                        .any(|x| x.as_type().is_some_and(|x| x.is_param(p.index)))
                })
            });
            if does && !decided && !asks.is_empty() {
                found = Some(with);
            }
        }
        found
    }

    /// A function's own type parameters that have only one type in Proverb: the
    /// hasher of another map is the usual one, and what has `SampleRange<T>` is a
    /// `Range<T>`.
    fn usual_types(&self, id: DefId, whole: GenericArgs<'tcx>) -> GenericArgs<'tcx> {
        let tcx = self.tcx;
        let mut whole = whole;
        for p in &tcx.generics_of(id).own_params {
            let me = match whole[p.index as usize].as_type() {
                Some(me) if me.is_param(p.index) => me,
                _ => continue,
            };
            let sig = tcx.fn_sig(id).instantiate(tcx, whole).skip_norm_wip();
            let sig = sig.skip_binder();
            let hasher = sig.inputs_and_output.iter().flat_map(|t| t.walk());
            let hasher = hasher.filter_map(|t| t.as_type()).find_map(|t| {
                let ty::Adt(def, args) = t.kind() else {
                    return None;
                };
                let at = args.iter().position(|x| x == me.into())?;
                let ty::Adt(_, own) = self.identity(def.did()).kind() else {
                    return None;
                };
                own[at].as_type().filter(|t| !t.has_non_region_param())
            });
            let range = || {
                let clauses = tcx.clauses_of(id).instantiate(tcx, whole).into_iter();
                let all: Vec<_> = clauses.map(|(c, _)| c.skip_norm_wip()).collect();
                let asks = all.iter().find_map(|c| {
                    let of = c.as_trait_clause()?.no_bound_vars()?.trait_ref;
                    (of.self_ty() == me && of.args.len() == 2).then_some(of)
                })?;
                let other = asks.args[1].as_type()?;
                let ty::Param(q) = other.kind() else {
                    return None;
                };
                let own = q.index < OWN && whole[q.index as usize] == other.into();
                let range = Ty::new_adt(
                    tcx,
                    tcx.adt_def(tcx.lang_items().range_struct()?),
                    tcx.mk_args(&[other.into()]),
                );
                let number = |t| put(tcx, t, q.index, tcx.types.u32);
                let args = tcx.mk_args(&[number(range).into(), tcx.types.u32.into()]);
                let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(self.env());
                (own && infcx
                    .type_implements_trait(asks.def_id, args, env)
                    .must_apply_modulo_regions())
                .then_some(range)
            };
            if let Some(is) = hasher.or_else(range) {
                whole = tcx.mk_args_from_iter(whole.iter().map(|a| match a.as_type() {
                    Some(t) => put(tcx, t, p.index, is).into(),
                    None => a,
                }));
            }
        }
        whole
    }

    /// With `lend`, a closure that Rust has no longer than the call is lent, so
    /// it may borrow. Without, each is a value.
    fn instances_with(
        &mut self,
        id: DefId,
        around: GenericArgs<'tcx>,
        name: &str,
        on: Option<Ty<'tcx>>,
        like: Option<Ty<'tcx>>,
        lend: bool,
    ) -> Answer<Vec<Function>> {
        let tcx = self.tcx;
        let mut choices: Vec<(ty::GenericParamDef, Vec<Ty<'tcx>>)> = Vec::new();
        let mut callbacks = HashMap::new();
        // `impl Send` is a type parameter without a name that can be written
        let outer: HashSet<Symbol> = (around.types().flat_map(|t| t.walk()))
            .filter_map(|x| match x.as_type()?.kind() {
                ty::Param(p) if p.index >= OWN => Some(p.name),
                _ => None,
            })
            .collect();
        let named = |p: &ty::GenericParamDef| {
            let name = p.name.as_str();
            let mut name = match name.chars().all(|c| c == '_' || c.is_alphanumeric()) {
                true => p.name,
                false => Symbol::intern(&format!("T{}", p.index)),
            };
            // the `T` of `fold_chunks<T>` beside that of a `Drain<T>`
            while outer.contains(&name) {
                name = Symbol::intern(&format!("{name}2"));
            }
            name
        };
        let whole = ty::GenericArgs::for_item(tcx, id, |p, _| {
            around
                .get(p.index as usize)
                .unwrap_or_else(|| match p.kind {
                    ty::GenericParamDefKind::Type { .. } => {
                        Ty::new_param(tcx, p.index, named(p)).into()
                    }
                    _ => tcx.mk_param_from_def(p),
                })
        });
        let mut whole = whole;
        // `R: Try<Output = T>`, which only the crate can name, is a `Result<T, R>`:
        // the caller picks the error
        for p in &tcx.generics_of(id).own_params {
            let me = match whole[p.index as usize].as_type() {
                Some(me) if me.is_param(p.index) => me,
                _ => continue,
            };
            let clauses = tcx.clauses_of(id).instantiate(tcx, whole).into_iter();
            let is = clauses.map(|(c, _)| c.skip_norm_wip()).find_map(|c| {
                let of = c.as_projection_clause()?.no_bound_vars()?;
                let asks = of.projection_term.trait_ref(tcx);
                let term = of.term.as_type()?;
                if asks.self_ty() != me || asks.args.len() != 1 || self.visible(asks.def_id) {
                    return None;
                }
                let result = tcx.get_diagnostic_item(sym::Result)?;
                let args = tcx.mk_args(&[term.into(), me.into()]);
                let is = Ty::new_adt(tcx, tcx.adt_def(result), args);
                (!term.walk().any(|x| x == me.into()) && self.always(asks.def_id, is)).then_some(is)
            });
            if let Some(is) = is {
                whole = tcx.mk_args_from_iter(whole.iter().map(|a| match a.as_type() {
                    Some(t) if t == me => is.into(),
                    _ => a,
                }));
            }
        }
        whole = self.usual_types(id, whole);
        if let Some(t) = like {
            whole = self
                .like(id, whole, t)
                .ok_or("no type parameter for its own type")?;
        }
        // the `T` of `I: IntoIterator<Item = T>` is no choice beside `I`
        for p in &tcx.generics_of(id).own_params {
            let me = match whole[p.index as usize].as_type() {
                Some(me) if me.is_param(p.index) => me,
                _ => continue,
            };
            let inside = |t: Ty<'tcx>| t.walk().any(|x| x == me.into());
            let is = tcx.clauses_of(id).instantiate(tcx, whole).into_iter();
            let is = is.map(|(c, _)| c.skip_norm_wip()).find_map(|c| {
                let of = c.as_projection_clause()?.no_bound_vars()?;
                let on = of.projection_term.args.types().next()?;
                let own = matches!(on.kind(), ty::Param(p) if p.index < OWN);
                let fits = own
                    && of.term.as_type() == Some(me)
                    && Some(of.def_id()) != tcx.lang_items().fn_once_output()
                    && !of.projection_term.args.types().any(inside);
                fits.then(|| of.projection_term.expect_ty().to_ty(tcx, ty::IsRigid::No))
            });
            if let Some(is) = is {
                let args = whole.iter().map(|a| match a.as_type() {
                    Some(t) => put(tcx, t, p.index, is).into(),
                    None => a,
                });
                whole = tcx.mk_args_from_iter(args);
            }
        }
        let asked = self.clauses(id, whole);
        let sig = tcx.fn_sig(id).instantiate(tcx, whole).skip_norm_wip();
        let shown = tcx.liberate_late_bound_regions(id, sig).inputs_and_output;
        let clauses: Vec<_> = (asked.iter().copied())
            .filter(|c| !self.implied(*c, shown))
            .collect();
        for clause in &clauses {
            // a method of every iterator, for those whose items are iterators
            if let ty::ClauseKind::Trait(of) = clause.kind().skip_binder()
                && !clause.has_non_region_param()
                && !clause.has_escaping_bound_vars()
            {
                let args = self.still(of.trait_ref.args);
                let args = tcx
                    .try_normalize_erasing_regions(self.env(), ty::Unnormalized::new(args))
                    .unwrap_or(args);
                let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(self.env());
                if !infcx
                    .type_implements_trait(of.def_id(), args, env)
                    .must_apply_modulo_regions()
                {
                    return Err(format!(
                        "the bound `{}: {}`{UNTRUE}",
                        of.self_ty(),
                        tcx.item_name(of.def_id())
                    ));
                }
            }
            if let ty::ClauseKind::Projection(of) = clause.kind().skip_binder()
                && !clause.has_non_region_param()
                && !clause.has_escaping_bound_vars()
                && let Some(term) = of.term.as_type()
            {
                let item = self.plain(of.projection_term.expect_ty().to_ty(tcx, ty::IsRigid::No));
                let item =
                    tcx.try_normalize_erasing_regions(self.env(), ty::Unnormalized::new(item));
                let item = item.ok();
                if item != Some(self.plain(term)) {
                    let other = item.is_some_and(|t| !t.has_aliases() && !t.has_param());
                    let end = if other { UNTRUE } else { "" };
                    return Err(format!("a type that has to be `{term}`{end}"));
                }
            }
            // `Box<str>` has no `write`, whose `T` is `Sized`
            if let ty::ClauseKind::Trait(of) = clause.kind().skip_binder()
                && Some(of.def_id()) == tcx.lang_items().sized_trait()
                && !of.self_ty().has_escaping_bound_vars()
                && !self.plain(of.self_ty()).has_non_region_param()
                && !self.plain(of.self_ty()).is_sized(tcx, self.env())
            {
                return Err(format!(
                    "the type `{}`, which has no fixed size",
                    of.self_ty()
                ));
            }
        }
        // the parameters that are closures, by their places in `types`
        let mut kept_closures: Vec<(usize, Ty<'tcx>)> = vec![];
        // one for which Rust has all types is lent for the call
        let simple =
            lend && (tcx.generics_of(id).own_params.iter()).all(|p| {
                !matches!(p.kind, ty::GenericParamDefKind::Type { .. })
                    || clauses.iter().any(|c| {
                        let of = c.as_trait_clause().map(|c| c.skip_binder());
                        of.is_some_and(|of| {
                            tcx.is_fn_trait(of.def_id()) && of.self_ty().is_param(p.index)
                        })
                    })
            }) && !(around.types().flat_map(|t| t.walk()))
                .filter_map(|x| x.as_type())
                .any(|x| matches!(x.kind(), ty::Param(p) if p.index >= OWN));
        // what it asks of the type parameters of its type
        let on_types = |reader: &Self, args| -> Answer<Vec<TypeParam>> {
            let mut clauses = reader.clauses(id, args);
            clauses.retain(|c| !reader.implied(*c, shown));
            let mut found = vec![];
            let mut seen = HashSet::new();
            for x in around
                .types()
                .flat_map(|t| t.walk())
                .filter_map(|x| x.as_type())
                .chain(reader.more.iter().copied())
            {
                if let ty::Param(p) = x.kind()
                    && p.index >= OWN
                    && seen.insert(x)
                {
                    let mut one = reader.bounds(&clauses, x, p.name.as_str(), true)?;
                    // and what the type asks itself
                    if let Some(own) = reader.on.iter().find(|own| own.name == one.name) {
                        one.and(own);
                    }
                    found.push(one);
                }
            }
            Ok(found)
        };
        let mut types = vec![];
        for p in &tcx.generics_of(id).own_params {
            match p.kind {
                ty::GenericParamDefKind::Lifetime => continue,
                ty::GenericParamDefKind::Const { .. } => return Err("a const parameter".into()),
                ty::GenericParamDefKind::Type { .. } => {}
            }
            let still = |t: Ty<'tcx>| {
                t.walk()
                    .any(|x| x.as_type().is_some_and(|x| x.is_param(p.index)))
            };
            if !(whole[p.index as usize].as_type()).is_some_and(still) {
                continue;
            }
            let bounds: Vec<_> = (asked.iter().copied())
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
                let me = Ty::new_param(tcx, p.index, named(p));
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
                if keeps || !simple {
                    // its bounds are read once all type arguments are known
                    kept_closures.push((types.len(), me));
                    types.push(TypeParam::new(named(p).as_str()));
                    continue;
                }
                callbacks.insert(p.index, call);
                continue;
            }
            // text that lives for the call. `'static` would let Rust keep it
            let strings = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.str_);
            let me = Ty::new_param(tcx, p.index, named(p));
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
            // `K` itself for the `Q` of `K: Borrow<Q>`
            let near = bounds.iter().filter_map(|b| match b.kind().skip_binder() {
                ty::ClauseKind::Trait(of) => Some(of.trait_ref.args.types().collect::<Vec<_>>()),
                _ => None,
            });
            let near: HashSet<_> = near
                .flatten()
                .filter(|t| matches!(t.kind(), ty::Param(p) if p.index >= OWN))
                .collect();
            let others = (clauses.iter().copied())
                .filter(|c| !c.as_type_outlives_clause().is_some() && !mentions(*c, p.index));
            let others: Vec<_> = ty::elaborate::elaborate(tcx, others).collect();
            // the program's types can have what is asked. Not so for `Into<X>` or
            // `ToString`, which text has, and everything with another trait
            let open = bounds.iter().all(|b| match b.kind().skip_binder() {
                ty::ClauseKind::Trait(of) => {
                    let id = of.def_id();
                    of.trait_ref.args.iter().all(|a| a == me.into())
                        && !self.follows(id)
                        && (self.sized().contains(&Some(id))
                            || tcx.trait_is_auto(id)
                            || tcx.lang_items().copy_trait() == Some(id)
                            || self.implementable(id).is_ok())
                }
                _ => false,
            });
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
                        let exact = args;
                        let args = tcx.erase_and_anonymize_regions(args);
                        let (infcx, env) =
                            tcx.infer_ctxt().build_with_typing_env(ty::TypingEnv::new(
                                ty::ParamEnv::new(tcx, others.clone()),
                                ty::TypingEnv::fully_monomorphized().typing_mode(),
                            ));
                        let bytes = *t == Ty::new_slice(tcx, tcx.types.u8);
                        let one = ty::TraitRef::new_from_args(tcx, of.def_id(), args);
                        let holds = |of: ty::TraitRef<'tcx>| {
                            // `K: Borrow<str>` is a bound of the method then, and so is
                            // `K: Hash` if the key is looked up by another `K`
                            let me = of.self_ty();
                            let own = matches!(me.kind(), ty::Param(p) if p.index >= OWN);
                            infcx
                                .type_implements_trait(of.def_id, of.args, env)
                                .must_apply_modulo_regions()
                                || own
                                    && (t.is_str()
                                        || bytes
                                        || *t == me && self.bound(of, me).is_some())
                        };
                        let why = self.because(one).unwrap_or_else(|| vec![one]);
                        why.into_iter().all(holds)
                            && match t.kind() {
                                ty::Ref(r, ..) if r.is_static() => {
                                    self.has_trait(of.def_id(), exact, vec![])
                                }
                                ty::Ref(..) => self.for_any_lifetime(of.def_id(), args),
                                _ => true,
                            }
                    }
                    // `Item = char` of an iterator, say, which bytes don't have
                    ty::ClauseKind::Projection(_) => *t != bytes,
                    _ => true,
                })
            };
            // `Self: Iterator<Item = &'a T>` says what `T` is
            let decided = clauses.iter().find_map(|c| match c.kind().skip_binder() {
                // but the program's closure says what it returns
                ty::ClauseKind::Projection(of)
                    if Some(of.def_id()) != tcx.lang_items().fn_once_output() =>
                {
                    let term = of.term.as_type()?;
                    let inside = |t: Ty<'tcx>| t.walk().any(|x| x.as_type() == Some(me));
                    if !inside(term) || of.projection_term.args.types().any(inside) {
                        return None;
                    }
                    let item = of.projection_term.expect_ty().to_ty(tcx, ty::IsRigid::No);
                    let item = self.plain(item);
                    let found =
                        tcx.try_normalize_erasing_regions(self.env(), ty::Unnormalized::new(item));
                    let found = found.ok();
                    let mut to = HashMap::new();
                    let is = found
                        .filter(|found| same(term, *found, &mut to))
                        .and_then(|_| to.get(&me.into())?.as_type());
                    let other =
                        is.is_none() && found.is_some_and(|t| !t.has_aliases() && !t.has_param());
                    let untrue = other.then(|| format!("the bound `{c}`{UNTRUE}"));
                    Some((is, untrue))
                }
                _ => None,
            });
            if let Some((found, untrue)) = decided {
                // `unzip` of an iterator over characters isn't there in Rust either
                // `copied` of an iterator over text, whose `T` would be `str`
                if let Some(t) = found
                    && !t.has_param()
                    && !t.is_sized(tcx, self.env())
                {
                    return Err(format!("the bound `{t}: Sized`{UNTRUE}"));
                }
                let Some(found) = found.filter(|t| fits(t)) else {
                    let why = || {
                        let name = p.name;
                        format!("the type parameter `{name}`, which a type of a trait decides")
                    };
                    return Err(untrue.unwrap_or_else(why));
                };
                choices.push((p.clone(), vec![found]));
                continue;
            }
            if let Ok(one) = self.bounds(&clauses, me, named(p).as_str(), false) {
                types.push(one);
                continue;
            }
            // what only the result has is the caller's to choose, as in `collect`
            let takes = (shown.iter().take(shown.len() - 1)).flat_map(|t| t.walk());
            let chosen =
                !takes.filter_map(|x| x.as_type()).any(|x| x == me) && shown[shown.len() - 1] == me;
            // the one function of the crate that the compiler makes is `from_value`
            if (open || chosen || id.is_local())
                && let Ok(one) = self.bounds(&clauses, me, named(p).as_str(), true)
            {
                types.push(one);
                continue;
            }
            let fit: Vec<_> = near
                .into_iter()
                .chain(some)
                .chain(itself)
                .filter(|t| !(kept && t.is_ref()))
                .filter_map(|t| {
                    // clap takes only a literal, if it takes text that is lent
                    let text = t.builtin_deref(true).is_some_and(|x| x.is_str());
                    let lives = Ty::new_imm_ref(tcx, tcx.lifetimes.re_static, tcx.types.str_);
                    match fits(&t) {
                        true => Some(t),
                        false => (text && fits(&lives)).then_some(lives),
                    }
                })
                .collect();
            if fit.is_empty() || bounds.len() < 2 {
                let why = match self.bounds(&clauses, me, named(p).as_str(), true) {
                    Ok(one) => {
                        types.push(one);
                        continue;
                    }
                    Err(why) => why,
                };
                return Err(format!(
                    "the type parameter `{}`, which nothing here decides, because of {why}",
                    p.name
                ));
            }
            choices.push((p.clone(), fit));
        }
        let generic = (around
            .types()
            .flat_map(|t| t.walk())
            .filter_map(|x| x.as_type()))
        .any(|x| matches!(x.kind(), ty::Param(p) if p.index >= OWN));
        let others = !types.is_empty() || generic || !choices.is_empty();
        if !callbacks.is_empty() && others {
            return Err("a closure that is kept beside one that is lent".into());
        }
        // only the last one has more than one form
        let last = choices.pop();
        for (p, fit) in choices {
            let args = whole.iter().map(|a| match a.as_type() {
                Some(t) => put(tcx, t, p.index, fit[0]).into(),
                None => a,
            });
            whole = tcx.mk_args_from_iter(args);
        }
        let closures = |reader: &mut Self, args, types: &[TypeParam]| {
            let mut clauses = reader.clauses(id, args);
            clauses.retain(|c| !reader.implied(*c, shown));
            let known = reader.closures(&clauses);
            let mut types = types.to_vec();
            for (at, me) in &kept_closures {
                known.clone()?;
                types[*at] = reader.bounds(&clauses, *me, &types[*at].name, true)?;
            }
            Ok::<_, String>(types)
        };
        let Some((p, fit)) = last else {
            let types = closures(self, whole, &types)?;
            let on_types = on_types(self, whole)?;
            return Ok(vec![
                self.instance(id, whole, name, on, callbacks, types, on_types)?,
            ]);
        };
        let mut out = Vec::new();
        let before = self.keys.clone();
        let mut why = None;
        // The first that crosses has the function's name.
        let mut plain = false;
        let mut fit = std::collections::VecDeque::from(fit);
        while let Some(t) = fit.pop_front() {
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
            let args = tcx.mk_args_from_iter(whole.iter().map(|a| match a.as_type() {
                Some(x) => put(tcx, x, p.index, t).into(),
                None => a,
            }));
            self.keys = before.clone();
            let made = closures(self, args, &types).and_then(|types| {
                let on_types = on_types(self, args)?;
                self.instance(id, args, &name, on, HashMap::new(), types, on_types)
            });
            if made.as_ref().is_err_and(|e| e == KEEPS) {
                // then the text has a lifetime, which the result names
                let kept = ty::EarlyParamRegion {
                    index: OWN + 900,
                    name: Symbol::intern("'kept"),
                };
                let kept = ty::Region::new_early_param(tcx, kept);
                fit.push_back(ty::fold_regions(tcx, t, |_, _| kept));
                continue;
            }
            match made {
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

    #[allow(clippy::too_many_arguments)]
    fn instance(
        &mut self,
        id: DefId,
        args: GenericArgs<'tcx>,
        name: &str,
        on: Option<Ty<'tcx>>,
        mut callbacks: HashMap<u32, (bool, Vec<Ty<'tcx>>, Ty<'tcx>)>,
        types: Vec<TypeParam>,
        around: Vec<TypeParam>,
    ) -> Answer<Function> {
        let tcx = self.tcx;
        let sig = tcx
            .liberate_late_bound_regions(id, tcx.fn_sig(id).instantiate(tcx, args).skip_norm_wip());
        // before the next step, which looks through `impl Future`
        let awaited = self.awaited(sig.output());
        let sig = self.named_through(sig);
        let awaited = awaited.map(|t| self.named_through(t));
        if sig.safety().is_unsafe() {
            return Err("`unsafe`, which needs a contract written by hand".into());
        }
        // A lifetime is a key if a value has it. Otherwise it is a borrow for the call.
        let output = awaited.unwrap_or(sig.output());
        let place = match output.kind() {
            ty::Ref(r, x, _) if text(*x) => Some(*r),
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
            if let ty::Ref(r, x, m) = t.kind()
                && r.is_static()
                && !(m.is_not() && text(*x))
            {
                return Err("a parameter that is borrowed for `'static`".into());
            }
        }
        for r in values {
            if self.key(r).is_none() {
                if r.is_erased() {
                    return Err(KEEPS.into());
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
            if value.ty_adt_def().is_some()
                && matches!(self.form(value)?, Form::Own { .. } | Form::Whole { .. })
            {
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
        // `self: Box<Self>` is a parameter as any other
        let own = sig.inputs().first().is_some_and(|t| {
            let value = t.builtin_deref(true).filter(|_| t.is_ref()).unwrap_or(*t);
            on.is_none_or(|on| self.plain(on) == self.plain(value))
        });
        let method = own && tcx.opt_associated_item(id).is_some_and(|a| a.is_method());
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
            } else if name == "self" {
                "this".to_string()
            } else {
                // `_` says nothing
                Some(for_c(clean(&name)))
                    .filter(|n| !n.is_empty())
                    .unwrap_or(format!("p{i}"))
            };
            if let ty::Param(p) = t.kind()
                && let Some((exclusive, inputs, ret)) = callbacks.remove(&p.index)
            {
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
                let known = self.implementable(of);
                let methods = self.trait_methods(of, known.is_ok())?;
                let by = if m.is_mut() { "&mut " } else { "&" };
                let path = crate::named!(tcx.def_path_str(of));
                out.push(Arg::Call(Callback {
                    param: name,
                    of: known.unwrap_or(tcx.item_name(of).to_string()),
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
                    // what every run of the program has, as a literal
                    ty::Ref(r, x, _) if r.is_static() && text(*x) => "'static",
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
                    if matches!(t.kind(), ty::Param(p) if closures.contains_key(&p.index)) {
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
        let check = with_types(&check, &[&around[..], &types].concat());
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
        let of_iterator = tcx.item_name(id).as_str() == "next"
            && tcx.opt_parent(id) == tcx.get_diagnostic_item(sym::Iterator)
            && !self.plain(output).needs_drop(tcx, self.env());
        Ok(Function {
            again: false,
            next: of_iterator,
            enters,
            waits: awaited.is_some(),
            name: clean(name),
            rust,
            args: out,
            ret,
            method,
            check,
            needs,
            types,
            on: around,
        })
    }

    /// The same with the types that it names through a trait, as
    /// `<Utc as TimeZone>::Offset`, where rustc knows them.
    fn named_through<T: ty::TypeFoldable<TyCtxt<'tcx>>>(&self, x: T) -> T {
        let (tcx, env) = (self.tcx, self.env());
        x.fold_with(&mut ty::BottomUpFolder {
            tcx,
            ty_op: |t| match t.kind() {
                ty::Alias(_, a)
                    if !t.has_escaping_bound_vars()
                        // `impl Display` is no name for what it stands for
                        && !matches!(a.kind, ty::AliasTyKind::Opaque { .. }) =>
                {
                    match free(t).next() {
                        None => tcx
                            .try_normalize_erasing_regions(env, ty::Unnormalized::new(t))
                            .unwrap_or(t),
                        Some(_) => self.with_lifetimes(t).unwrap_or(t),
                    }
                }
                _ => t,
            },
            lt_op: |r| r,
            ct_op: |c| c,
        })
    }

    /// Whether a path names it in public.
    fn visible(&self, id: DefId) -> bool {
        id.is_local() || self.tcx.visible_parent_map(()).contains_key(&id)
    }

    /// Whether a type has a trait, whatever its parameters are.
    fn always(&self, of: DefId, t: Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        let sized = tcx.lang_items().sized_trait().unwrap();
        let params = t.walk().filter_map(|x| x.as_type());
        let params = params.filter(|x| matches!(x.kind(), ty::Param(_)));
        let sized = params.map(|x| ty::TraitRef::new(tcx, sized, [x]).upcast(tcx));
        let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(ty::TypingEnv::new(
            ty::ParamEnv::new(tcx, sized),
            ty::TypingEnv::fully_monomorphized().typing_mode(),
        ));
        infcx
            .type_implements_trait(of, [t], env)
            .must_apply_modulo_regions()
    }

    /// What `c` asks of the types in a `Result`, if it is about one.
    fn of_result(&self, c: ty::Clause<'tcx>) -> Option<Vec<ty::Clause<'tcx>>> {
        let tcx = self.tcx;
        let result = |t: Ty<'tcx>| match t.kind() {
            ty::Adt(def, args) if tcx.is_diagnostic_item(sym::Result, def.did()) => Some(*args),
            _ => None,
        };
        if let Some(of) = c.as_projection_clause().and_then(|c| c.no_bound_vars()) {
            let of = of.projection_term.trait_ref(tcx);
            return (result(of.self_ty()).is_some() && !self.visible(of.def_id)).then(Vec::new);
        }
        let of = c.as_trait_clause()?.no_bound_vars()?.trait_ref;
        let args = result(of.self_ty())?;
        if tcx.trait_is_auto(of.def_id) {
            let parts = args.types().filter(|t| t.has_param());
            return Some(
                parts
                    .map(|t| ty::TraitRef::new(tcx, of.def_id, [t]).upcast(tcx))
                    .collect(),
            );
        }
        (of.args.len() == 1 && self.always(of.def_id, of.self_ty())).then(Vec::new)
    }

    /// Whether a clause names a parameter of something else than the type.
    fn others(&self, c: ty::Clause<'tcx>) -> bool {
        let mut found = false;
        c.fold_with(&mut ty::BottomUpFolder {
            tcx: self.tcx,
            ty_op: |t| {
                found |= matches!(t.kind(), ty::Param(p) if p.index < OWN);
                t
            },
            lt_op: |r| r,
            ct_op: |c| c,
        });
        found
    }

    fn plain_trait(&self, of: ty::TraitRef<'tcx>) -> ty::TraitRef<'tcx> {
        ty::TraitRef::new_from_args(self.tcx, of.def_id, self.still(of.args))
    }

    /// What is known where `asked` is, with the type parameters in `t` and `more`.
    fn env_with(
        &self,
        t: Ty<'tcx>,
        more: &[Ty<'tcx>],
        asked: &[ty::Clause<'tcx>],
    ) -> ty::ParamEnv<'tcx> {
        let tcx = self.tcx;
        let params = t.walk().filter_map(|x| x.as_type());
        let params = params.filter(|x| matches!(x.kind(), ty::Param(_)));
        let plain = params.chain(more.iter().copied()).flat_map(|x| {
            let of = self.sized().into_iter().flatten();
            of.map(move |of| ty::TraitRef::new(tcx, of, [x]).upcast(tcx))
        });
        let all = plain.chain(asked.iter().copied());
        let all: Vec<_> = ty::elaborate::elaborate(tcx, all).collect();
        ty::ParamEnv::new(tcx, all)
    }

    /// The same with a type parameter for each type that belongs to another one: for
    /// `I: ParallelIterator` and `F: Fn(I::Item)` it is `I: ParallelIterator<Item =
    /// I_Item>` and `F: Fn(I_Item)`. Also for those in what belongs to `of`.
    fn opened(
        &self,
        t: Ty<'tcx>,
        mut asked: Vec<ty::Clause<'tcx>>,
        of: Option<ty::TraitRef<'tcx>>,
    ) -> (Vec<ty::Clause<'tcx>>, Vec<Ty<'tcx>>) {
        let tcx = self.tcx;
        let mut more: Vec<Ty<'tcx>> = vec![];
        let mut names: HashSet<String> = (t.walk().filter_map(|x| x.as_type()))
            .filter(|x| matches!(x.kind(), ty::Param(_)))
            .map(|x| x.to_string())
            .collect();
        loop {
            let env = self.env_with(t, &more, &asked);
            let env = ty::TypingEnv::new(env, self.env().typing_mode());
            let plain = |x: Ty<'tcx>| {
                let x = tcx.erase_and_anonymize_regions(x);
                tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(x))
                    .unwrap_or(x)
            };
            let above = of.into_iter().flat_map(|of| {
                let all = ty::elaborate::supertraits(tcx, ty::Binder::dummy(of));
                all.map(|of| of.skip_binder())
            });
            let belongs = above.flat_map(|of| {
                let items = tcx.associated_item_def_ids(of.def_id).iter().copied();
                let items = items.filter(|m| {
                    tcx.def_kind(*m) == DefKind::AssocTy
                        && tcx.generics_of(*m).own_params.is_empty()
                });
                items.map(move |m| Ty::new_projection(tcx, ty::IsRigid::No, m, of.args))
            });
            let mut found = vec![];
            for x in belongs {
                aliases(plain(x), &mut found);
            }
            for c in &asked {
                // `<I as ParallelIterator>::Item = I_Item` says it already
                let said = c.as_projection_clause().and_then(|c| c.no_bound_vars());
                if said.is_some_and(|c| c.term.as_type().is_some_and(|t| more.contains(&t))) {
                    continue;
                }
                c.fold_with(&mut ty::BottomUpFolder {
                    tcx,
                    ty_op: |x| {
                        aliases(x, &mut found);
                        x
                    },
                    lt_op: |r| r,
                    ct_op: |c| c,
                });
            }
            let inner = found.into_iter().find_map(|x| {
                let ty::Alias(_, a) = x.kind() else {
                    return None;
                };
                let ty::AliasTyKind::Projection { def_id } = a.kind else {
                    return None;
                };
                let of = a.trait_ref(tcx);
                let ty::Param(me) = of.self_ty().kind() else {
                    return None;
                };
                let whole = a.args.types().all(|x| !x.has_aliases())
                    && a.args.len() == of.args.len()
                    && !x.has_escaping_bound_vars()
                    && self.visible(def_id);
                whole.then(|| (def_id, of, format!("{}_{}", me.name, tcx.item_name(def_id))))
            });
            let Some((id, on, mut name)) = inner.filter(|_| more.len() < 12) else {
                return (asked, more);
            };
            while !names.insert(name.clone()) {
                name += "_";
            }
            let index = OWN + 100 + more.len() as u32;
            let new = Ty::new_param(tcx, index, Symbol::intern(&name));
            more.push(new);
            let same_args = self.still(on.args);
            let put = |c: ty::Clause<'tcx>| {
                c.fold_with(&mut ty::BottomUpFolder {
                    tcx,
                    ty_op: |x| match x.kind() {
                        ty::Alias(_, a)
                            if matches!(a.kind, ty::AliasTyKind::Projection { def_id } if def_id == id)
                                && self.still(a.args) == same_args =>
                        {
                            new
                        }
                        _ => x,
                    },
                    lt_op: |r| r,
                    ct_op: |c| c,
                })
            };
            // what it was said to be is said of the parameter now
            let said = |c: &ty::Clause<'tcx>| {
                let of = c.as_projection_clause().and_then(|c| c.no_bound_vars());
                of.is_some_and(|of| {
                    of.def_id() == id && self.still(of.projection_term.args) == same_args
                })
            };
            asked.retain(|c| !said(c));
            asked = asked.into_iter().map(put).collect();
            let term = ty::AliasTerm::new_from_args(
                tcx,
                ty::AliasTermKind::ProjectionTy { def_id: id },
                on.args,
            );
            if !tcx.is_fn_trait(on.def_id) {
                asked.push(on.upcast(tcx));
            }
            asked.push(
                ty::ProjectionClause {
                    projection_term: term,
                    term: new.into(),
                }
                .upcast(tcx),
            );
            // `type Item: Send`
            let own = tcx
                .item_bounds(id)
                .instantiate(tcx, on.args)
                .skip_norm_wip();
            for c in own {
                let c = put(c);
                let of = c.as_trait_clause().and_then(|c| c.no_bound_vars());
                if of.is_some_and(|of| {
                    of.self_ty() == new && !self.sized().contains(&Some(of.def_id()))
                }) {
                    asked.push(c);
                }
            }
            let mut seen = HashSet::new();
            asked.retain(|c| seen.insert(*c));
        }
    }

    /// A `Drain<T>` is `Send` if `T` is, or if it is `Sync`. Proverb has one bound
    /// for both.
    fn sends(&self, of: ty::TraitRef<'tcx>) -> Option<Vec<ty::Clause<'tcx>>> {
        let tcx = self.tcx;
        let all = [
            tcx.get_diagnostic_item(sym::Send),
            tcx.lang_items().sync_trait(),
            tcx.lang_items().unpin_trait(),
        ];
        let t = of.self_ty();
        let params = t.walk().filter_map(|x| x.as_type());
        let params: Vec<_> = params
            .filter(|x| matches!(x.kind(), ty::Param(p) if p.index >= OWN))
            .collect();
        if params.is_empty() || params == [t] || !all.contains(&Some(of.def_id)) {
            return None;
        }
        let env = self.assume(t, &[self.sized().to_vec(), all.to_vec()].concat());
        let env = ty::TypingEnv::new(env, self.env().typing_mode());
        let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(env);
        let has = infcx
            .type_implements_trait(of.def_id, [self.plain(t)], env)
            .must_apply_modulo_regions();
        let each = params
            .into_iter()
            .map(|x| ty::TraitRef::new(tcx, of.def_id, [x]).upcast(tcx));
        has.then(|| each.collect())
    }

    /// What a generic type asks of its type parameters to have a trait, if it asks
    /// something: a `GzEncoder<W>` is a `Write` if `W` is.
    fn asked_of(&self, of: ty::TraitRef<'tcx>, depth: usize) -> Option<Vec<ty::Clause<'tcx>>> {
        let tcx = self.tcx;
        let t = of.self_ty();
        let own = |x: GenericArg<'tcx>| {
            x.as_type()
                .is_some_and(|x| matches!(x.kind(), ty::Param(p) if p.index >= OWN))
        };
        if !t.is_adt()
            || !t.walk().any(own)
            || depth > 3
            || tcx.trait_is_auto(of.def_id)
            || self.known(of.upcast(tcx))
        {
            return None;
        }
        let lifetimes = free(t).collect::<HashSet<_>>().len();
        let all = self.headers(of.def_id, t, of.args, lifetimes);
        // also one for every type that has another trait, which this one may not have
        (all.into_iter().filter(|(_, known)| known.is_empty()))
            .find_map(|(clauses, _)| self.all_asked(clauses, depth))
    }

    /// The same for what one implementation asks.
    fn all_asked(
        &self,
        mut clauses: Vec<ty::Clause<'tcx>>,
        depth: usize,
    ) -> Option<Vec<ty::Clause<'tcx>>> {
        let tcx = self.tcx;
        let own = |x: GenericArg<'tcx>| {
            x.as_type()
                .is_some_and(|x| matches!(x.kind(), ty::Param(p) if p.index >= OWN))
        };
        // the `R` of `impl<I, F: Fn(I::Item) -> R, R> .. for Map<I, F>` is what `F` gives
        loop {
            let is = clauses.iter().find_map(|c| {
                let of = c.as_projection_clause()?.no_bound_vars()?;
                let me = of.term.as_type()?;
                let open = matches!(me.kind(), ty::Param(p) if p.index < OWN);
                let is = of.projection_term.expect_ty().to_ty(tcx, ty::IsRigid::No);
                (open && !is.walk().any(|x| x == me.into())).then_some((me, is))
            });
            let Some((me, is)) = is else { break };
            clauses = (clauses.into_iter())
                .map(|c| self.replaced(c, me, is))
                .collect();
            clauses.retain(|c| {
                let of = c.as_projection_clause().and_then(|c| c.no_bound_vars());
                !of.is_some_and(|of| {
                    let on = of.projection_term.expect_ty().to_ty(tcx, ty::IsRigid::No);
                    of.term.as_type() == Some(on)
                })
            });
        }
        if clauses.iter().any(|c| self.others(*c)) {
            return None;
        }
        let mut out = vec![];
        for c in clauses {
            let of = c.as_trait_clause().and_then(|c| c.no_bound_vars());
            // it says something of another generic type, which has to be so too
            let on = of.filter(|of| {
                let t = of.self_ty();
                t.is_adt() && t.walk().any(own) && !tcx.trait_is_auto(of.def_id())
            });
            match on {
                Some(_) if self.known(c) => {}
                Some(of) => out.extend(self.asked_of(of.trait_ref, depth + 1)?),
                None => out.push(c),
            }
        }
        Some(out)
    }

    /// Why a type has a trait that names a type parameter of the type around the
    /// function, if all types have it that have others: `str: Equivalent<K>` because
    /// of `K: Borrow<str>`, which is a bound on `K`.
    fn because(&self, of: ty::TraitRef<'tcx>) -> Option<Vec<ty::TraitRef<'tcx>>> {
        let tcx = self.tcx;
        let own = |t: Ty<'tcx>| matches!(t.kind(), ty::Param(p) if p.index >= OWN);
        let names =
            (of.args.types().skip(1)).any(|t| t.walk().any(|x| x.as_type().is_some_and(own)));
        let open = |t: Ty<'tcx>| matches!(t.kind(), ty::Param(p) if p.index < OWN);
        if !names || open(of.self_ty()) || !self.follows(of.def_id) || self.known(of.upcast(tcx)) {
            return None;
        }
        let [only] = tcx.trait_impls_of(of.def_id).blanket_impls() else {
            return None;
        };
        let header = tcx.impl_trait_header(*only).trait_ref;
        let header = header.instantiate_identity().skip_norm_wip();
        let mut to = HashMap::new();
        let fits = (header.args.types().zip(of.args.types())).all(|(a, b)| same(a, b, &mut to));
        if !fits || header.args.types().count() != of.args.len() {
            return None;
        }
        let args = ty::GenericArgs::identity_for_item(tcx, *only);
        let args: Option<Vec<_>> = args.iter().map(|a| to.get(&a).copied()).collect();
        let clauses = tcx.clauses_of(*only).instantiate(tcx, tcx.mk_args(&args?));
        (clauses.into_iter())
            .map(|(c, _)| c.skip_norm_wip().as_trait_clause()?.no_bound_vars())
            .map(|c| Some(c?.trait_ref))
            .filter(|c| c.is_none_or(|of| !self.sized().contains(&Some(of.def_id))))
            .collect()
    }

    /// What a function asks of its type arguments.
    fn clauses(&self, id: DefId, args: GenericArgs<'tcx>) -> Vec<ty::Clause<'tcx>> {
        let clauses = self.tcx.clauses_of(id).instantiate(self.tcx, args);
        (clauses.into_iter())
            .map(|(c, _)| self.named_through(c.skip_norm_wip()))
            .flat_map(|c| {
                if let Some(all) = self.of_result(c) {
                    return all;
                }
                let of = c.as_trait_clause().and_then(|c| c.no_bound_vars());
                let why = of.and_then(|of| self.because(of.trait_ref));
                if let Some(all) = why {
                    return all.into_iter().map(|of| of.upcast(self.tcx)).collect();
                }
                if let (Some(of), Some((with, asked))) = (of, &self.with)
                    && self.plain_trait(of.trait_ref) == self.plain_trait(*with)
                {
                    return asked.clone();
                }
                let why = of.and_then(|of| self.asked_of(of.trait_ref, 0));
                why.unwrap_or_else(|| vec![c])
            })
            .flat_map(|c| {
                let of = c.as_trait_clause().and_then(|c| c.no_bound_vars());
                let why = of.and_then(|of| self.sends(of.trait_ref));
                why.unwrap_or_else(|| vec![c])
            })
            // `I::Item` is `I::Item`, once it stands for `T`
            .filter(|c| match c.kind().skip_binder() {
                ty::ClauseKind::Projection(p) if !c.has_escaping_bound_vars() => {
                    let is = p
                        .projection_term
                        .expect_ty()
                        .to_ty(self.tcx, ty::IsRigid::No);
                    p.term.as_type() != Some(is)
                }
                _ => true,
            })
            .collect()
    }

    /// The type that `<Chars<'a> as ParallelIterator>::Item` stands for, with the
    /// lifetimes that it has.
    fn with_lifetimes(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        // rustc can't relate a lifetime that is already erased
        if t.has_erased_regions() {
            return None;
        }
        let (infcx, env) = (self.tcx.infer_ctxt()).build_with_typing_env(self.env());
        let all = rustc_trait_selection::traits::ObligationCtxt::new(&infcx);
        let cause = rustc_middle::traits::ObligationCause::dummy();
        let is = all.normalize(&cause, env, ty::Unnormalized::new(t));
        let known = matches!(
            all.evaluate_obligations_error_on_ambiguity(),
            rustc_infer::traits::TraitErrors::NoErrors
        ) && (all.resolve_regions(rustc_hir::def_id::CRATE_DEF_ID, env, [])).is_empty();
        (infcx.deeply_resolve_via_region_graph(is).ok()).filter(|_| known)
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
                // the program passes what lives forever
                ty::Ref(r, x, _) if r.is_static() && text(*x) => t.to_string(),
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
            [names, vec![TYPES.into()]].concat().join(", "),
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

    /// What the closure of a bound is given and returns, without lifetimes.
    fn shape(&self, clauses: &[ty::Clause<'tcx>], bound: &ty::Clause<'tcx>) -> Option<Shape<'tcx>> {
        let tcx = self.tcx;
        let of = bound.as_trait_clause()?;
        let of = tcx.instantiate_bound_regions_with_erased(of);
        let me = of.self_ty();
        let ret = clauses.iter().find_map(|c| {
            let p = c.as_projection_clause()?;
            if Some(p.item_def_id()) != tcx.lang_items().fn_once_output() {
                return None;
            }
            let p = tcx.instantiate_bound_regions_with_erased(p);
            (p.projection_term.args.type_at(0) == me).then(|| p.term.expect_type())
        });
        // `<Parser as Typed>::Value` is a type that is known here
        let plain = |t| {
            let t = tcx.erase_and_anonymize_regions(t);
            tcx.try_normalize_erasing_regions(self.env(), ty::Unnormalized::new(t))
                .unwrap_or(t)
        };
        let inputs = plain(of.trait_ref.args.type_at(1));
        Some((of.def_id(), inputs, plain(ret.unwrap_or(tcx.types.unit))))
    }

    /// Makes the traits for the closures that these bounds ask for.
    fn closures(&mut self, clauses: &[ty::Clause<'tcx>]) -> Answer<()> {
        for c in clauses {
            let of = c.as_trait_clause();
            if !of.is_some_and(|of| self.tcx.is_fn_trait(of.def_id())) {
                continue;
            }
            let shape = (self.shape(clauses, c)).ok_or("a closure of an unknown type")?;
            if !self.called.contains_key(&shape) {
                let known = self.call(shape)?;
                self.called.insert(shape, known);
            }
        }
        Ok(())
    }

    /// The trait for a closure type, with its arguments, and the type in Rust.
    fn call(&mut self, (of, inputs, ret): Shape<'tcx>) -> Answer<(String, String)> {
        let tcx = self.tcx;
        // `T` of any function is `T0_` of the trait
        let mut given: Vec<Ty<'tcx>> = vec![];
        let own = |i: usize| {
            let name = Symbol::intern(&format!("T{i}_"));
            Ty::new_param(tcx, OWN + 950 + i as u32, name)
        };
        let plain = |t: Ty<'tcx>, given: &mut Vec<Ty<'tcx>>| {
            t.fold_with(&mut ty::BottomUpFolder {
                tcx,
                ty_op: |t| {
                    if !matches!(t.kind(), ty::Param(_)) {
                        return t;
                    }
                    let at = given.iter().position(|x| *x == t).unwrap_or_else(|| {
                        given.push(t);
                        given.len() - 1
                    });
                    own(at)
                },
                lt_op: |r| r,
                ct_op: |c| c,
            })
        };
        let ins = plain(inputs, &mut given);
        let inside = given.len();
        let out = plain(ret, &mut given);
        let shape = (of, ins, out);
        let own: Vec<_> = (0..given.len()).map(own).collect();
        let name = match self.shapes.get(&shape) {
            Some(name) => name.clone(),
            None => {
                let mut call = self.new_call(shape, &own, inside)?;
                let mut name = format!("rust_{}", call.kind);
                let parts = call.function.args.iter().skip(1);
                let parts = parts.filter_map(|a| match a {
                    Arg::Plain(p) => Some(p.form.proverb()),
                    Arg::Call(_) => None,
                });
                let ret = Some(call.function.ret.proverb()).filter(|r| r != "()");
                for part in parts.chain(ret) {
                    let part = part.replace(|c: char| !c.is_alphanumeric(), " ");
                    name += "_";
                    name += &part.split_whitespace().collect::<Vec<_>>().join("_");
                }
                while self.facts.calls.contains_key(&name) || self.taken.contains_key(&name) {
                    name += "_";
                }
                let mut me = TypeParam::new("Self0");
                let of = applied_call(&name, &call.params, inside);
                me.traits.push((of, String::new()));
                call.function.on.insert(0, me);
                self.facts.calls.insert(name.clone(), call);
                self.shapes.insert(shape, name.clone());
                name
            }
        };
        let mut shown = vec![];
        for t in given {
            shown.push(self.form(t)?.proverb());
        }
        let ty::Tuple(xs) = inputs.kind() else {
            return Err("a closure of an unknown type".into());
        };
        let xs: Vec<_> = (xs.iter()).map(|x| crate::named!(x.to_string())).collect();
        let rust = crate::named!(format!("{}({}) -> {ret}", tcx.item_name(of), xs.join(", ")));
        Ok((applied_call(&name, &shown, inside), rust))
    }

    fn new_call(
        &mut self,
        (of, inputs, ret): Shape<'tcx>,
        params: &[Ty<'tcx>],
        inside: usize,
    ) -> Answer<Call> {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        let (kind, mode) = match () {
            () if lang.fn_trait() == Some(of) => ("Fn", "&"),
            () if lang.fn_mut_trait() == Some(of) => ("FnMut", "&mut"),
            () if lang.fn_once_trait() == Some(of) => ("FnOnce", ""),
            () => return Err("an `async` closure".into()),
        };
        let ty::Tuple(xs) = inputs.kind() else {
            return Err("a closure of an unknown type".into());
        };
        let whole = |of: &str, rust: String, mode: &str| match mode {
            "" => Form::Whole {
                proverb: of.into(),
                rust,
                keys: vec![],
            },
            _ => Form::WholeRef {
                proverb: of.into(),
                rust,
                keys: vec![],
                key: None,
                exclusive: mode == "&mut",
            },
        };
        let mut args = vec![Arg::Plain(Param {
            name: "self".into(),
            mode,
            form: whole("Self0", "Self0".into(), mode),
        })];
        for (i, t) in xs.iter().enumerate() {
            let no = || format!("a closure that is given `{t}`");
            let form = match t.kind() {
                // the inner one is a value, which is passed on
                ty::Ref(_, x, m) if m.is_not() && lends_text(*x) => {
                    Form::Copied(Box::new(self.form(*x).map_err(|_| no())?))
                }
                // the languages may lay a tuple out differently, so it is copied
                ty::Ref(_, x, m)
                    if m.is_not() && matches!(x.kind(), ty::Tuple(xs) if xs.iter().all(copied)) =>
                {
                    Form::Copied(Box::new(self.form(*x)?))
                }
                // the value itself is lent, which both languages write alike
                ty::Ref(_, x, m) if !x.is_str() && !matches!(x.kind(), ty::Slice(_)) => {
                    let of = self.form(*x).map_err(|_| no())?;
                    let same = matches!(
                        of,
                        Form::Scalar(..)
                            | Form::Char
                            | Form::Float(_)
                            | Form::Own { .. }
                            | Form::Whole { .. }
                    );
                    if !same || !of.keys().is_empty() {
                        return Err(no());
                    }
                    let mode = if m.is_mut() { "&mut" } else { "&" };
                    whole(&of.proverb(), self.rust(*x), mode)
                }
                _ => self.form(t).map_err(|_| no())?,
            };
            let ok = match &form {
                Form::WholeRef { .. } | Form::Whole { .. } | Form::Own { .. } => true,
                Form::Text { exclusive, .. } => !exclusive,
                Form::Copied(_) => true,
                form => gives(form, &|_| true),
            };
            if !ok || !form.keys().is_empty() {
                return Err(no());
            }
            args.push(Arg::Plain(Param {
                name: format!("a{i}"),
                mode: match t.kind() {
                    ty::Ref(_, _, m) if m.is_mut() => "&mut",
                    ty::Ref(..) => "&",
                    _ => "",
                },
                form,
            }));
        }
        let given = self.form(ret)?;
        // `AsyncFd<T>` asks something of `T`
        let mut clauses = vec![];
        for t in (inputs.walk().chain(ret.walk())).filter_map(|x| x.as_type()) {
            if let ty::Adt(def, args) = t.kind() {
                let asked = tcx.clauses_of(def.did()).instantiate(tcx, *args);
                clauses.extend(asked.into_iter().map(|c| c.0.skip_norm_wip()));
            }
        }
        self.closures(&clauses)?;
        let types = (params.iter().enumerate())
            .map(|(i, t)| self.bounds(&clauses, *t, &format!("T{i}_"), true))
            .collect::<Answer<Vec<_>>>()?;
        let borrows = ret.walk().any(|x| x.as_region().is_some());
        if borrows || !gives(&given, &|_| true) {
            return Err(format!("a closure that returns `{ret}`"));
        }
        let (named, lives) = self.for_each_lifetime(inputs);
        let ty::Tuple(named) = named.kind() else {
            unreachable!("it was one")
        };
        let inputs = named.iter().map(|x| crate::named!(x.to_string()));
        Ok(Call {
            kind,
            params: (0..params.len()).map(|i| format!("T{i}_")).collect(),
            given: inside,
            inputs: inputs.collect(),
            lives: lives.len(),
            output: crate::named!(ret.to_string()),
            function: Function {
                name: "call".into(),
                rust: String::new(),
                args,
                ret: given,
                method: true,
                check: String::new(),
                needs: None,
                waits: false,
                again: false,
                next: false,
                enters: false,
                types: vec![],
                on: types,
            },
        })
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

    /// What the program implements, for a value that it lends as a `dyn`. With
    /// `short`, without the methods that have a default.
    fn trait_methods(&mut self, of: DefId, short: bool) -> Answer<Vec<Method>> {
        if self.tcx.trait_def(of).safety.is_unsafe() {
            let name = self.tcx.item_name(of);
            return Err(format!(
                "the trait `{name}`, which is `unsafe` to implement"
            ));
        }
        let mut out = Vec::new();
        for m in self.tcx.associated_item_def_ids(of).to_vec() {
            if short
                && self
                    .tcx
                    .associated_item(m)
                    .defaultness(self.tcx)
                    .has_value()
            {
                continue;
            }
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

/// Whether the program can give Rust a value of this form as a result. Only
/// `Self` may be generic for a member of a trait, where Rust may choose types.
fn gives(form: &Form, generic: &dyn Fn(&str) -> bool) -> bool {
    let gives = |x: &Form| gives(x, generic);
    match form {
        Form::Option(x) => gives(x),
        Form::Result(x, y) => gives(x) && gives(y),
        Form::Tuple(xs) => xs.iter().all(gives),
        Form::Mirror { variants, .. } => {
            (variants.iter().flat_map(|v| &v.fields)).all(|(_, f)| gives(f))
        }
        Form::Whole { proverb, .. } => generic(proverb),
        Form::Unit | Form::Scalar(..) | Form::Char | Form::Float(_) | Form::Wide(_) => true,
        Form::Own { .. } => true,
        _ => false,
    }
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

/// Whether it is text, or a slice of numbers.
fn text(t: Ty<'_>) -> bool {
    t.is_str() || matches!(t.kind(), ty::Slice(e) if e.is_integral())
}

/// Why text that is lent for a call won't do.
const KEEPS: &str = "a result that keeps the text it was given";

/// Whether it is `&str`.
fn lends_text(t: Ty<'_>) -> bool {
    matches!(t.kind(), ty::Ref(_, x, m) if m.is_not() && x.is_str())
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

/// Whether a type is one of a row that may have no end, as `Rev<Rev<Rev<I>>>`:
/// more than four types with arguments lie in each other, or three of one kind. The
/// crate `typenum` writes a number as a type, one binary digit in another: those up to
/// 4095 are fine.
fn grows<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> bool {
    fn deeper<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>, around: &mut Vec<DefId>) -> bool {
        match t.kind() {
            ty::Adt(def, _) if tcx.crate_name(def.did().krate).as_str() == "typenum" => {
                let digits = t.walk().filter_map(|x| x.as_type());
                let digits = digits.filter(|x| match x.kind() {
                    ty::Adt(_, args) => args.types().next().is_some(),
                    _ => false,
                });
                digits.count() > 12
            }
            ty::Adt(def, args) if args.types().next().is_some() => {
                let id = def.did();
                if around.len() == 4 || around.iter().filter(|a| **a == id).count() == 2 {
                    return true;
                }
                around.push(id);
                let found = args.types().any(|t| deeper(tcx, t, around));
                around.pop();
                found
            }
            ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => deeper(tcx, *t, around),
            ty::Tuple(ts) => ts.iter().any(|t| deeper(tcx, t, around)),
            ty::Alias(_, a) => a.args.types().any(|t| deeper(tcx, t, around)),
            _ => false,
        }
    }
    deeper(tcx, t, &mut vec![])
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

/// What rustc checks, with its type parameters.
fn with_types(check: &str, types: &[TypeParam]) -> String {
    let all: Vec<_> = types.iter().map(TypeParam::checked).collect();
    check.replace(TYPES, &all.join(", "))
}

/// `x` with a type in the place of one parameter.
/// The bound that has `c` as a part, and the type that `c` is about: for
/// `I::Item: Into<Str>` these are `I: IntoIterator` and `Item`.
fn part<'tcx>(tcx: TyCtxt<'tcx>, c: ty::Clause<'tcx>) -> Option<(ty::TraitRef<'tcx>, Symbol)> {
    let on = match c.kind().skip_binder() {
        ty::ClauseKind::Trait(t) => t.self_ty(),
        ty::ClauseKind::TypeOutlives(o) => o.0,
        ty::ClauseKind::Projection(p) if Some(p.def_id()) != tcx.lang_items().fn_once_output() => {
            p.projection_term.expect_ty().to_ty(tcx, ty::IsRigid::No)
        }
        _ => return None,
    };
    if c.has_escaping_bound_vars() || on.has_escaping_bound_vars() {
        return None;
    }
    match on.kind() {
        ty::Alias(_, a) if let ty::AliasTyKind::Projection { def_id } = a.kind => {
            let of = a.trait_ref(tcx);
            (a.args.len() == of.args.len()).then(|| (of, tcx.item_name(def_id)))
        }
        _ => None,
    }
}

/// The types in `t` that belong to others.
fn aliases<'tcx>(t: Ty<'tcx>, out: &mut Vec<Ty<'tcx>>) {
    let all = t.walk().filter_map(|x| x.as_type());
    out.extend(all.filter(|x| matches!(x.kind(), ty::Alias(..))));
}

/// A type without parameters and lifetimes.
fn closed(t: Ty<'_>) -> bool {
    !t.has_param() && free(t).next().is_none()
}

fn mentions<'tcx>(c: ty::Clause<'tcx>, index: u32) -> bool {
    let args = match c.kind().skip_binder() {
        ty::ClauseKind::Trait(of) => of.trait_ref.args,
        ty::ClauseKind::Projection(of) => of.projection_term.args,
        _ => return true,
    };
    (args.types().flat_map(|t| t.walk())).any(|x| x.as_type().is_some_and(|x| x.is_param(index)))
}

fn put<'tcx>(tcx: TyCtxt<'tcx>, x: Ty<'tcx>, index: u32, by: Ty<'tcx>) -> Ty<'tcx> {
    x.fold_with(&mut ty::BottomUpFolder {
        tcx,
        ty_op: |t| if t.is_param(index) { by } else { t },
        lt_op: |r| r,
        ct_op: |c| c,
    })
}

/// What type parameters stand for.
type Known<'tcx> = HashMap<GenericArg<'tcx>, GenericArg<'tcx>>;

/// What the parameters in `a` stand for if it is `b`.
fn same<'tcx>(a: Ty<'tcx>, b: Ty<'tcx>, to: &mut Known<'tcx>) -> bool {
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
        (ty::Ref(_, x, m), ty::Ref(_, y, n)) if m == n => same(*x, *y, to),
        (ty::Tuple(xs), ty::Tuple(ys)) if xs.len() == ys.len() => {
            xs.iter().zip(ys.iter()).all(|(x, y)| same(x, y, to))
        }
        _ => a == b,
    }
}

/// The same where `b` may have parameters that only one type will do for: `T` is
/// `u8` if a `Vec<u8>` is to be a `Vec<T>`.
fn fits<'tcx>(a: Ty<'tcx>, b: Ty<'tcx>, to: &mut Known<'tcx>, known: &mut Known<'tcx>) -> bool {
    match (a.kind(), b.kind()) {
        (ty::Param(_), _) => same(a, b, to),
        (_, ty::Param(_)) if !a.has_param() => {
            *known.entry(b.into()).or_insert(a.into()) == a.into()
        }
        (ty::Adt(d, xs), ty::Adt(e, ys)) if d == e => {
            xs.iter()
                .zip(ys.iter())
                .all(|(x, y)| match (x.as_type(), y.as_type()) {
                    (Some(x), Some(y)) => fits(x, y, to, known),
                    _ => {
                        to.insert(x, y);
                        true
                    }
                })
        }
        (ty::Tuple(xs), ty::Tuple(ys)) if xs.len() == ys.len() => {
            (xs.iter().zip(ys.iter())).all(|(x, y)| fits(x, y, to, known))
        }
        _ => same(a, b, to),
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

/// A parameter is one in a C header too.
fn for_c(name: String) -> String {
    let taken = [
        "asm", "auto", "case", "char", "default", "do", "double", "float", "goto", "int", "long",
        "register", "short", "signed", "sizeof", "switch", "typedef", "union", "unsigned", "void",
        "volatile",
    ];
    match taken.contains(&name.as_str()) {
        true => name + "_",
        false => name,
    }
}

/// Words that Proverb keeps for itself.
fn clean(name: &str) -> String {
    let taken = [
        "at",
        "exists",
        "export",
        "final",
        "forall",
        "gives",
        "import",
        "interface",
        "logic",
        "needs",
        "prop",
        "prove",
        "rewrite",
        "snap",
        "trusted",
        "unfold",
        "union",
        "using",
    ];
    if taken.contains(&name) {
        format!("{name}_")
    } else {
        name.trim_start_matches("r#")
            .trim_start_matches('_')
            .to_string()
    }
}
