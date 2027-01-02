//! Independent checker for explicit dependent proof terms.
//!
//! The input format is shared with the Lean-kernel comparison adapter, not
//! with the legacy untyped proof-search scaffold. Definitions are admitted in
//! dependency order, only after their claimed type and body check. No user
//! axiom, opaque body omission, metavariable, or unchecked recursive constant
//! can enter this environment.

pub mod corpus;
mod inductive;
pub use inductive::{Ctor, Inductive};
mod linear;
mod memo;
mod prelude;
mod record;
mod writes;
pub use record::{Judgement, Judgements};
pub mod seal;
pub mod stored;
pub mod unfold;

use crate::intern::FxMap as HashMap;
use crate::layered::LayeredVec;
use crate::shared::SharedTerm;
use memo::{Dense, Memo, Reach};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

/// The rejection of an application whose argument is not of the
/// function's domain.
pub const WRONG_ARGUMENT: &str = "logical argument has the wrong type";
/// The same, where the domain is a proposition: the argument is a proof
/// of another one. In a definition from source this is the program's
/// error, since the typer checks every type but a proof's proposition.
pub const WRONG_PROOF: &str = "proof argument proves another proposition";
/// The rejection of a definition whose value is not of its type.
pub const WRONG_VALUE: &str = "inferred and claimed types differ";
/// The same, where the claimed type is a proposition: the value is a proof
/// of another one.
pub const WRONG_RESULT: &str = "the value proves another proposition than the claimed one";
/// The rejection of a defined variable of a context whose value is not of
/// its type.
pub const WRONG_ENTRY: &str = "a defined variable's value has another type";

/// What to say of a value whose inferred type is not its claimed one, whose
/// sort is `sort`: a proof is of another proposition.
fn mismatch(sort: u32) -> String {
    if sort == 0 { WRONG_RESULT } else { WRONG_VALUE }.into()
}

/// Diagnostic evidence from a failed annotation: the `let`, and its index
/// in the leading chain where it has one. Export it only when admission
/// fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FailedBinding {
    Leading(usize, Box<Term>),
    Nested(Box<Term>),
}

mod fork;
use fork::{ForkMap, ForkTable, Share};
mod definitions;
pub use definitions::Definitions;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Term {
    Sort {
        level: Level,
    },
    Bound {
        index: u32,
    },
    Constant {
        name: String,
        levels: Vec<Level>,
    },
    App {
        r#fn: Box<Term>,
        arg: Box<Term>,
    },
    Lam {
        domain: Box<Term>,
        body: Box<Term>,
    },
    Pi {
        domain: Box<Term>,
        body: Box<Term>,
    },
    LetE {
        r#type: Box<Term>,
        value: Box<Term>,
        body: Box<Term>,
    },
    Nat {
        value: String,
    },
}
impl Term {
    /// The names the term mentions.
    pub fn constants(&self) -> BTreeSet<&str> {
        fn go<'t>(t: &'t Term, out: &mut BTreeSet<&'t str>) {
            match t {
                Term::Constant { name, .. } => {
                    out.insert(name);
                }
                Term::App { r#fn: a, arg: b }
                | Term::Lam { domain: a, body: b }
                | Term::Pi { domain: a, body: b } => {
                    go(a, out);
                    go(b, out);
                }
                Term::LetE {
                    r#type,
                    value,
                    body,
                } => {
                    go(r#type, out);
                    go(value, out);
                    go(body, out);
                }
                Term::Sort { .. } | Term::Bound { .. } | Term::Nat { .. } => {}
            }
        }
        let mut out = BTreeSet::new();
        go(self, &mut out);
        out
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Definition {
    #[serde(
        default,
        rename = "levelParams",
        skip_serializing_if = "crate::proof_kernel::omit_zero"
    )]
    pub level_params: u32,
    pub name: String,
    pub r#type: SharedTerm,
    pub value: SharedTerm,
    #[serde(default, rename = "opaqueBody")]
    pub opaque_body: bool,
}
/// Counts include the pinned library. Clients can reuse judgments after
/// an opaque edit, but only an exact hit can retain the old environment.
#[derive(Default)]
pub(crate) struct AdmissionReuse {
    pub count: usize,
    pub exact: bool,
    pub same_interface: bool,
    /// With the same interface, the opaque definitions with another value.
    pub edited: Vec<String>,
}

fn omit_zero(n: &u32) -> bool {
    *n == 0 && !crate::chapter13::terms::as_ids()
}
impl Definition {
    /// Inference reads the statement. Conversion and explicit reduction
    /// can read the value only when transparent. An exported unfolding
    /// equation is a separate declaration with its own statement.
    fn same_interface(&self, other: &Self) -> bool {
        let Self {
            name,
            level_params,
            r#type,
            opaque_body,
            value,
        } = self;
        name == &other.name
            && *level_params == other.level_params
            && r#type == &other.r#type
            && *opaque_body == other.opaque_body
            && (*opaque_body || value == &other.value)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Request {
    /// Level parameters of the final judgement, independent of the declarations.
    #[serde(default, rename = "levelParams", skip_serializing_if = "omit_zero")]
    pub level_params: u32,
    /// Admitted in order, before the definitions (RFC 0031).
    #[serde(default)]
    pub inductives: Vec<Inductive>,
    #[serde(default)]
    pub definitions: Vec<Definition>,
    /// Inductive types only the prelude builds or takes apart: their
    /// constructors and recursor are admitted but may not be named.
    #[serde(default)]
    pub reserved: Vec<String>,
    pub term: Term,
    pub r#type: Term,
}

mod levels;
pub use levels::Level;
type Result<T> = std::result::Result<T, String>;

use proverb_store::terms::{
    Args, Counts, Id, Ids, Layer, List, Numeral, PAYLOADS, Store, Sym, View, is_numeral, tag,
};

/// A constant's name: its interned symbol, compared by number, and its
/// text, compared with names written in the kernel.
#[derive(Clone, Debug)]
struct Name {
    sym: Sym,
    text: Arc<str>,
}
impl PartialEq for Name {
    fn eq(&self, other: &Name) -> bool {
        self.sym == other.sym
    }
}
impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        &*self.text == *other
    }
}
impl Name {
    fn as_str(&self) -> &str {
        &self.text
    }
}
impl std::ops::Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        &self.text
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct ContextId(usize);

/// A telescope: the variables that judgements from outside may name, the
/// outermost first. Each is a [`Node::Local`] whose level is its place
/// here. A term that comes in with bound variables beyond its own binders
/// means these ([`Kernel::open`]), and one that goes out is turned back
/// ([`Kernel::close`]).
///
/// The rules need none of it. A variable carries its type and value, so
/// what a term's type is, what it reduces to and what it equals depend on
/// the term alone, and each is worked out once however the telescope grows.
#[derive(Default)]
struct Context {
    level_params: u32,
    variables: Vec<Id>,
    /// The identity of the telescope that ends at each variable.
    ids: Vec<ContextId>,
}

/// The form of a type or proposition that reduces no further
/// ([`Kernel::form`]). Two of different forms are never equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    Pi,
    /// An inductive type, by its constant.
    Of(Id),
}

impl Context {
    /// The first `n` variables.
    fn truncate(&mut self, n: usize) {
        self.variables.truncate(n);
        self.ids.truncate(n);
    }
}
/// A term's head, read from the store: names with their text.
#[derive(Clone, Debug)]
enum Node {
    Sort(u32),
    /// A variable of a binder inside the term, by how many binders are
    /// between. Judgements are made of terms with none that no binder of
    /// the term binds: a binder is entered by putting a [`Node::Local`] in.
    Bound(u32),
    /// A variable in scope: its level, its type, and its value when a `let`
    /// binds it (a local definition, unfolded where reduction reaches it, as
    /// Lean's kernel does). The level is above that of every variable the
    /// type and the value name, and tells the variables of one scope apart.
    Local(u32, Id, Option<Id>),
    Constant(Name, List),
    /// A function that is not a call, and all the arguments it is given
    /// ([`Kernel::spine`]).
    App(Id, Args),
    Lam(Id, Id),
    Pi(Id, Id),
    Let(Id, Id, Id),
    /// A numeral without leading zeros ([`Kernel::number`]).
    Nat(Numeral),
}
#[derive(Clone)]
struct Admitted {
    /// The definition itself. Copies of an environment share it, so one
    /// can tell that another has the same definition.
    source: Arc<Definition>,
    ty: Id,
    value: Id,
    opaque: bool,
    /// How many level parameters it has.
    params: u32,
    /// Exactly the prelude's definition of this name
    /// (`prelude::quotient_definitions`), whose `Nat.div` and `Nat.mod`
    /// the kernel computes natively on two numerals.
    native: bool,
    /// Exactly the prelude's definition of one of
    /// [`prelude::LIST_OPERATIONS`], which [`Kernel::native_element`] reads.
    list_operation: bool,
}

impl Reach for Admitted {
    fn reach(&self) -> Counts {
        self.ty.reach().max(self.value.reach())
    }
}

/// The values of nested binders, outermost first, by number: the same
/// values have the same number, so a table keyed by them hashes one number.
/// Each list is a shorter one and the value after it. A list that starts at
/// [`Values::LETS`] holds the values of a chain of lets, each of which
/// stands under the names before it.
#[derive(Clone, Copy)]
struct Values {
    number: u32,
    /// How much of the store holds its values.
    reach: Counts,
}

impl Values {
    const NONE: Values = Values::empty(0);
    const LETS: Values = Values::empty(1);

    const fn empty(number: u32) -> Values {
        let reach = Counts {
            places: 0,
            names: 0,
            lists: 0,
        };
        Values { number, reach }
    }
}
impl PartialEq for Values {
    fn eq(&self, other: &Values) -> bool {
        self.number == other.number
    }
}
impl Eq for Values {}
impl std::hash::Hash for Values {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.number.hash(h);
    }
}
impl Reach for Values {
    fn reach(&self) -> Counts {
        self.reach
    }
}

#[derive(Clone)]
struct ValueLists {
    /// The number of the last list made. A number is never reused.
    last: u32,
    index: Memo<(Values, Id), Values>,
}

impl Default for ValueLists {
    fn default() -> ValueLists {
        ValueLists {
            last: Values::LETS.number,
            index: Memo::default(),
        }
    }
}

/// The values to put in for nested binders, outermost first.
#[derive(Clone, Copy)]
struct Put<'a> {
    values: &'a [Id],
    list: Values,
    /// For the values of a chain of lets, the list of the values before
    /// each. Empty when the values stand beside each other.
    before: &'a [Values],
}

impl ValueLists {
    fn push(&mut self, list: Values, value: Id) -> Values {
        if let Some(&longer) = self.index.get(&(list, value)) {
            return longer;
        }
        self.last = (self.last.checked_add(1)).expect("fewer lists than numbers");
        let longer = Values {
            number: self.last,
            reach: list.reach.max(value.reach()),
        };
        self.index.insert((list, value), longer);
        longer
    }
}

/// Hash-consed terms and normalization caches live for one checked logical
/// environment. A changed body does not mutate a previously admitted name.
#[derive(Default)]
struct Kernel {
    store: Store,
    /// The text of each symbol, and the value of each symbol that is the
    /// digits of a numeral.
    names: ForkTable<Option<Arc<str>>>,
    numerals: ForkTable<Option<Arc<BigUint>>>,
    /// The lists of levels of the constants taken in are among the store's
    /// first of this number.
    lists: u32,
    /// What each node needs around it, by its place; `None` for one the
    /// kernel has not taken in yet (made in the store by Core, or held by a
    /// store below this one), which [`Kernel::take`] checks and fills.
    needs: Dense<Option<Needs>>,
    /// A successful external read with no rewriting, by a node's place. This
    /// records syntax and constant visibility only. Cleared on reservation
    /// and truncated to the common prefix when changing stores. A term that
    /// names a variable in scope is not kept here but in `read_open`.
    read_back: Dense<bool>,
    /// The same for the constants themselves, by symbol: the number of
    /// levels that the name was read with.
    read_names: Dense<Option<u32>>,
    /// The same for a term that names variables in scope, with a telescope
    /// that holds them all: its length and its identity.
    read_open: Memo<Id, (u32, ContextId)>,
    /// The same for the variables alone, of terms the kernel made
    /// ([`Kernel::stands_under`]).
    stands: Memo<Id, (u32, ContextId)>,
    definitions: Memo<String, Admitted>,
    /// The definitions of a library checked when it was built
    /// ([`Kernel::admit_checked`]): admitted by name, and read in (their
    /// terms taken into `definitions`) only when first used, since a
    /// program uses few of a library's definitions. Reading in changes no
    /// judgement: a checked definition is never checked again.
    checked_defs: Arc<HashMap<String, Arc<Definition>>>,
    /// Admitted inductive types (RFC 0031): each type's declaration and
    /// type, and each constructor's type and index.
    inductives: Memo<String, Arc<inductive::Admitted>>,
    inductive_types: Memo<String, Id>,
    ctor_of: ForkMap<String, (String, usize)>,
    /// Reserved inductive types: their constructors and recursor may not
    /// be named ([`CheckedLogicEnv::reserve`]).
    reserved: Arc<HashSet<String>>,
    at_levels: Memo<(Id, List), Id>,
    // The type being checked can name itself before it is admitted.
    pending_params: u32,
    /// Set while a stored library is loaded: its inductive types were
    /// checked when the library was built, so their universes are not
    /// checked again ([`CheckedLogicEnv::with_stored_inductives_in`]).
    stored_types: bool,
    primitive_types: Memo<(String, Vec<u32>), Id>,
    /// The identity of each telescope: of the one before its last variable,
    /// and that variable.
    contexts: Memo<(ContextId, Id), ContextId>,
    /// The type of each term that was checked to have one. Definition
    /// environments extend immutably; admitted names never change.
    inferred: Memo<(Id, bool), Id>,
    /// The types [`Kernel::known_type`] read, keyed as `inferred` is. A
    /// term here was not checked, so `infer` never takes its answer here.
    known_types: Memo<(Id, bool), Id>,
    normalized: Memo<Id, Id>,
    /// How many elements [`Kernel::length_up_to`] found a list to have, and
    /// whether looking further finds no more.
    lengths: Memo<Id, (Id, bool)>,
    /// What [`Kernel::picked`] found.
    picks: Memo<Id, (u32, Option<u32>)>,
    /// The writes that made each list that [`Kernel::writes`] was asked about.
    writes: Memo<Id, writes::Writes>,
    /// What [`Kernel::equal`] answered, keyed as `inferred` is, in the
    /// order asked; an error is not kept. Comparing two applications asks
    /// about their arguments several times over (before unfolding, after,
    /// and along the spine), so without this the work doubles or worse with
    /// each level of nesting.
    compared: Memo<(Id, Id, bool), bool>,
    // Source comparison computes primitives/beta/let while preserving the
    // compact names of sealed declarations. It must not reuse delta-reduction
    // entries from ordinary kernel checking (or populate that cache).
    comparison_normalized: Memo<Id, Id>,
    preserve_definitions: bool,
    /// `Nat.div` and `Nat.mod` of numerals, and `List.get` at one, are
    /// unfolded rather than computed natively: only in tests that compare the two.
    unfold_native: bool,
    /// A term with values put in for its outer binders
    /// ([`Kernel::put_values`]), by the term, the values and the binders
    /// above it.
    instantiated: Memo<(Id, Values, u32), Id>,
    /// [`Kernel::shift`].
    shifted: Memo<(Id, u32, u32), Id>,
    /// The way back, keyed alike: a term with variables in scope turned
    /// into outer binders ([`Kernel::close`]).
    closed_over: Memo<(Id, Values, u32), Id>,
    /// A term with the variables of `let`s from a level on replaced by
    /// their values ([`Kernel::leave_lets`]).
    left: Memo<(Id, u32), Id>,
    values: ValueLists,
    /// The lineage of the store the tables and caches were last filled
    /// under ([`CheckedLogicEnv::with_store`]).
    lineage: Vec<Layer>,
    /// The number of the next context made: numbers are never reused, so
    /// a cache entry of a context forgotten is never found again.
    next_context: usize,
    /// Diagnostic only: the `let` whose value was last found not to have
    /// its type, and how many binders it is under in the term whose
    /// inference failed. Each binder that the failure passes on its way out
    /// is added, so a definition can report the `let` as it was written.
    mismatched_let: Option<(Id, u32)>,
}

/// What a term needs around it to mean something.
#[derive(Clone, Copy, Default)]
struct Needs {
    binders: u32,
    level: u32,
    params: u32,
}

impl Needs {
    fn and(self, b: Needs) -> Needs {
        Needs::of(
            self.binders.max(b.binders),
            self.level.max(b.level),
            self.params.max(b.params),
        )
    }
    fn of(binders: u32, level: u32, params: u32) -> Needs {
        Needs {
            binders,
            level,
            params,
        }
    }
    fn under_binder(self) -> Needs {
        Needs {
            binders: self.binders.saturating_sub(1),
            ..self
        }
    }
}
/// `n` as the index of a bound variable.
fn index(n: Option<u32>) -> Result<u32> {
    let fits = n.filter(|n| *n < PAYLOADS);
    fits.ok_or_else(|| "binder index overflow".into())
}
impl Kernel {
    /// Note what the tables take in from here on, for [`Self::back`].
    fn mark(&mut self) {
        self.needs.mark();
        self.read_back.mark();
        self.read_names.mark();
        self.definitions.mark();
        self.inductives.mark();
        self.inductive_types.mark();
        self.primitive_types.mark();
        self.at_levels.mark();
        self.contexts.mark();
        self.inferred.mark();
        self.known_types.mark();
        self.normalized.mark();
        self.lengths.mark();
        self.picks.mark();
        self.writes.mark();
        self.comparison_normalized.mark();
        self.compared.mark();
        self.closed_over.mark();
        self.left.mark();
        self.read_open.mark();
        self.stands.mark();
        self.values.index.mark();
        self.instantiated.mark();
        self.shifted.mark();
    }

    /// Take back all the tables took in since [`Self::mark`]. Every answer
    /// goes, not only those that rest on something admitted since: a term
    /// in one, or its being known, may name it. The text of a symbol and
    /// the binders a term needs are the same whatever is admitted, so they
    /// stay, and no number is used again.
    fn back(&mut self) {
        self.needs.back();
        self.read_back.back();
        self.read_names.back();
        self.definitions.back();
        self.inductives.back();
        self.inductive_types.back();
        self.primitive_types.back();
        self.at_levels.back();
        self.contexts.back();
        self.inferred.back();
        self.known_types.back();
        self.normalized.back();
        self.lengths.back();
        self.picks.back();
        self.writes.back();
        self.comparison_normalized.back();
        self.compared.back();
        self.closed_over.back();
        self.left.back();
        self.read_open.back();
        self.stands.back();
        self.values.index.back();
        self.instantiated.back();
        self.shifted.back();
    }

    /// Forget every table entry and cached result that speaks of more of a
    /// store than `kept`.
    fn forget_past(&mut self, kept: Counts) {
        let (places, names) = (kept.places as usize, kept.names as usize);
        if self.needs.len() <= places
            && self.names.len().max(self.numerals.len()) <= names
            && self.lists <= kept.lists
        {
            return;
        }
        // a checked definition read in past what is kept is read in again
        // when next used
        for name in self.definitions.past(kept) {
            assert!(
                self.checked_defs.contains_key(name),
                "the admitted definition {name} is not in the store the kernel works in"
            );
        }
        self.definitions.forget_past(kept);
        let types = self.inductive_types.past(kept);
        if let Some(name) = types.chain(self.inductives.past(kept)).next() {
            panic!("the admitted inductive type {name} is not in the store the kernel works in");
        }
        self.inductives.forget_past(kept);
        self.inductive_types.forget_past(kept);
        self.needs.truncate(places);
        self.read_back.truncate(places);
        self.read_names.truncate(names);
        self.names.truncate(names);
        self.numerals.truncate(names);
        self.lists = self.lists.min(kept.lists);
        self.primitive_types.forget_past(kept);
        self.at_levels.forget_past(kept);
        self.contexts.forget_past(kept);
        self.inferred.forget_past(kept);
        self.known_types.forget_past(kept);
        self.normalized.forget_past(kept);
        self.lengths.forget_past(kept);
        self.picks.forget_past(kept);
        self.writes.forget_past(kept);
        self.comparison_normalized.forget_past(kept);
        self.compared.forget_past(kept);
        self.closed_over.forget_past(kept);
        self.left.forget_past(kept);
        self.read_open.forget_past(kept);
        self.stands.forget_past(kept);
        self.values.index.forget_past(kept);
        self.instantiated.forget_past(kept);
        self.shifted.forget_past(kept);
    }

    /// Extend `context` by a variable of type `ty`, with `value` where a
    /// `let` binds it.
    fn bind(&mut self, context: &mut Context, ty: Id, value: Option<Id>) -> Result<()> {
        let level = u32::try_from(context.variables.len()).map_err(|_| "too many variables")?;
        let variable = self.local(level, ty, value)?;
        let key = (context.ids.last().copied().unwrap_or_default(), variable);
        let id = match self.contexts.get(&key) {
            Some(&id) => id,
            None => {
                self.next_context += 1;
                let id = ContextId(self.next_context);
                self.contexts.insert(key, id);
                id
            }
        };
        context.variables.push(variable);
        context.ids.push(id);
        Ok(())
    }
    /// The variable in scope of this level, type and value.
    fn local(&mut self, level: u32, ty: Id, value: Option<Id>) -> Result<Id> {
        let around = value.map_or(self.needs(ty), |v| self.needs(ty).and(self.needs(v)));
        if around.binders > 0 || around.level > level {
            return Err("a variable's type names what is not in scope before it".into());
        }
        level.checked_add(1).ok_or("too many variables")?;
        Ok(self.intern(Node::Local(level, ty, value)))
    }

    fn node(&self, id: Id) -> Node {
        match self.store.view(id) {
            View::Sort { level } => Node::Sort(level),
            View::Bound { index } => Node::Bound(index),
            View::Local {
                level,
                r#type,
                value,
            } => Node::Local(level, r#type, value),
            View::Constant { name, levels } => Node::Constant(self.name_of(name), levels),
            View::App { r#fn, args } => Node::App(r#fn, args),
            View::Lam { domain, body } => Node::Lam(domain, body),
            View::Pi { domain, body } => Node::Pi(domain, body),
            View::LetE {
                r#type,
                value,
                body,
            } => Node::Let(r#type, value, body),
            View::Nat { value } => Node::Nat(value),
        }
    }
    fn name_of(&self, s: Sym) -> Name {
        Name {
            sym: s,
            text: self.names[s.0 as usize]
                .clone()
                .expect("a name's text is kept when it is made"),
        }
    }
    /// The number that a numeral writes.
    fn number(&self, n: Numeral) -> Cow<'_, BigUint> {
        match n.number() {
            Some(small) => Cow::Owned(small.into()),
            None => Cow::Borrowed(
                n.sym()
                    .and_then(|s| self.numerals[s.0 as usize].as_deref())
                    .expect("a numeral's value is kept when it is made"),
            ),
        }
    }
    /// The symbol `text`, its text kept.
    fn sym(&mut self, text: &str) -> Sym {
        let s = self.store.sym(text);
        self.keep_name(s, text);
        s
    }
    fn keep_name(&mut self, s: Sym, text: &str) {
        let i = s.0 as usize;
        if self.names.get(i).is_none_or(Option::is_none) {
            self.names.set(i, Some(text.into()));
        }
    }
    fn mk_nat(&mut self, v: BigUint) -> Id {
        if let Some(small) = v.to_u32().and_then(Numeral::of) {
            return self.intern(Node::Nat(small));
        }
        let n = self.store.numeral(&v.to_string());
        let at = n.sym().expect("not a small one").0 as usize;
        if self.numerals.get(at).is_none_or(Option::is_none) {
            self.numerals.set(at, Some(Arc::new(v)));
        }
        self.intern(Node::Nat(n))
    }
    fn mk_constant(&mut self, name: &str, levels: &[u32]) -> Id {
        let name = self.sym(name);
        let levels = self.store.list(levels);
        self.constant_at(name, levels)
    }
    /// The constant `name`, whose text is kept.
    fn constant_at(&mut self, name: Sym, levels: List) -> Id {
        self.lists = self.lists.max(levels.0 + 1);
        let id = self.store.constant_at(name, levels);
        if !self.taken(id) {
            let params = self.params_of(levels);
            self.fill_needs(id, Needs::of(0, 0, params));
        }
        id
    }
    fn levels(&self, l: List) -> Vec<u32> {
        self.store.items(l).to_vec()
    }
    /// The universe of this level.
    fn sort(&mut self, level: u32) -> Result<Id> {
        if level >= PAYLOADS {
            return Err("universe level overflow".into());
        }
        if level >= proverb_store::terms::levels::OPEN {
            self.lists = self.store.counts().lists;
        }
        Ok(self.intern(Node::Sort(level)))
    }
    #[inline(always)]
    fn needs(&self, id: Id) -> Needs {
        match id.place() {
            Some(place) => (self.needs.get(place as usize).copied().flatten())
                .expect("a term the kernel has taken in"),
            None => match id.bound() {
                Some(index) => Needs::of(index + 1, 0, 0),
                None if id.no_levels() => Needs::default(),
                None => self.needs_of_leaf(id),
            },
        }
    }
    /// Of a sort or a constant that is an id alone.
    fn needs_of_leaf(&self, id: Id) -> Needs {
        let params = match id.kind() {
            tag::SORT => match self.store.view(id) {
                View::Sort { level } => self.store.level_arity(level),
                _ => 0,
            },
            tag::CONSTANT => match self.store.view(id) {
                View::Constant { levels, .. } => self.params_of(levels),
                _ => 0,
            },
            _ => 0,
        };
        Needs::of(0, 0, params)
    }
    fn params_of(&self, l: List) -> u32 {
        (self.store.items(l).iter())
            .filter(|&&u| u >= proverb_store::terms::levels::OPEN)
            .map(|&l| self.store.level_arity(l))
            .max()
            .unwrap_or(0)
    }
    /// `e` with the levels `us` put in for its parameters.
    fn at_levels(&mut self, e: Id, us: List) -> Result<Id> {
        if self.needs(e).params == 0 {
            return Ok(e);
        }
        if let Some(&v) = self.at_levels.get(&(e, us)) {
            return Ok(v);
        }

        let out = match self.node(e) {
            Node::Sort(l) => {
                let l = self.store.level_at(l, us)?;
                self.sort(l)?
            }
            Node::Constant(n, ls) => {
                let ls = self.at_list(ls, us)?;
                self.constant_at(n.sym, ls)
            }
            Node::App(f, args) => self.map_call(f, args, |k, e| k.at_levels(e, us))?,
            Node::Lam(a, b) => {
                let n = Node::Lam(self.at_levels(a, us)?, self.at_levels(b, us)?);
                self.intern(n)
            }
            Node::Pi(a, b) => {
                let n = Node::Pi(self.at_levels(a, us)?, self.at_levels(b, us)?);
                self.intern(n)
            }
            Node::Let(a, b, c) => {
                let n = Node::Let(
                    self.at_levels(a, us)?,
                    self.at_levels(b, us)?,
                    self.at_levels(c, us)?,
                );
                self.intern(n)
            }
            Node::Local(..) | Node::Bound(_) | Node::Nat(_) => {
                return Err("levels put into an open term".into());
            }
        };
        self.at_levels.insert((e, us), out);
        Ok(out)
    }
    fn at_list(&mut self, ls: List, us: List) -> Result<List> {
        if self.params_of(ls) == 0 {
            return Ok(ls);
        }
        let mut levels = self.levels(ls);
        for u in &mut levels {
            *u = self.store.level_at(*u, us)?;
        }
        Ok(self.store.list(&levels))
    }
    #[inline]
    fn binders(&self, id: Id) -> u32 {
        match id.place() {
            Some(_) => self.needs(id).binders,
            None => id.bound().map_or(0, |i| i + 1),
        }
    }
    /// The first level above every variable in scope that `id` names.
    fn level(&self, id: Id) -> u32 {
        if id.place().is_none() {
            0
        } else {
            self.needs(id).level
        }
    }
    /// Whether the tables have what they keep of `id`, if they keep any.
    fn taken(&self, id: Id) -> bool {
        id.place().is_none_or(|place| {
            let needs = self.needs.get(place as usize);
            needs.is_some_and(Option::is_some)
        })
    }
    fn intern(&mut self, n: Node) -> Id {
        let view = match &n {
            Node::Sort(level) => View::Sort { level: *level },
            Node::Bound(index) => View::Bound { index: *index },
            Node::Local(level, r#type, value) => View::Local {
                level: *level,
                r#type: *r#type,
                value: *value,
            },
            Node::Constant(name, levels) => View::Constant {
                name: name.sym,
                levels: *levels,
            },
            Node::App(r#fn, args) => View::App {
                r#fn: *r#fn,
                args: *args,
            },
            Node::Lam(domain, body) => View::Lam {
                domain: *domain,
                body: *body,
            },
            Node::Pi(domain, body) => View::Pi {
                domain: *domain,
                body: *body,
            },
            Node::Let(r#type, value, body) => View::LetE {
                r#type: *r#type,
                value: *value,
                body: *body,
            },
            Node::Nat(n) => View::Nat { value: *n },
        };
        let i = self.store.mk(view);
        if !self.taken(i) {
            self.fill(i, &n);
        }
        i
    }
    fn app(&mut self, f: Id, a: Id) -> Id {
        self.apps(f, &[a])
    }
    /// The call of `f` with `args`, after its own where it is a call.
    fn apps(&mut self, f: Id, args: &[Id]) -> Id {
        if args.is_empty() {
            return f;
        }
        let i = self.store.call(f, args);
        self.fill_call(i, f, args);
        i
    }

    fn fill_call(&mut self, i: Id, f: Id, args: &[Id]) {
        if !self.taken(i) {
            let of = |&id: &Id| self.needs(id);
            let needs = args.iter().map(of).fold(self.needs(f), Needs::and);
            self.fill_needs(i, needs);
        }
    }
    /// Fill the tables of `i`, a node whose head is `n` and whose parts the
    /// kernel has taken in.
    fn fill(&mut self, i: Id, n: &Node) {
        let of = |id: Id| self.needs(id);
        let needs = match n {
            // what its type and value name is below its level
            Node::Local(level, ty, value) => Needs::of(
                0,
                *level + 1,
                of(*ty).params.max(value.map_or(0, |v| of(v).params)),
            ),
            Node::App(function, args) => {
                let args = self.store.args(*args);
                args.into_iter().map(of).fold(of(*function), Needs::and)
            }
            Node::Lam(domain, body) | Node::Pi(domain, body) => {
                of(*domain).and(of(*body).under_binder())
            }
            Node::Let(ty, value, body) => of(*ty).and(of(*value)).and(of(*body).under_binder()),
            Node::Constant(_, levels) => Needs::of(0, 0, self.params_of(*levels)),
            Node::Sort(_) | Node::Bound(_) | Node::Nat(_) => return,
        };
        self.fill_needs(i, needs);
    }
    fn fill_needs(&mut self, i: Id, needs: Needs) {
        let place = i.place().expect("a leaf says itself what it needs");
        self.needs.set(place as usize, Some(needs));
    }
    /// Whether `name` is a constant the environment knows, at `levels`
    /// universe levels.
    fn check_constant(&self, name: &str, args: &[u32]) -> Result<()> {
        let levels = args.len();
        if let Some(arity) = prelude::arity(name) {
            if arity != levels {
                return Err(format!("wrong universe arity for {name}"));
            }
        } else if self.definitions.contains_key(name) || self.checked_defs.contains_key(name) {
            let arity = self.source(name).unwrap().level_params as usize;
            if args.contains(&0) {
                return Err(format!("Prop as a level argument of {name}"));
            }
            if levels != arity {
                return Err(format!("wrong universe arity for {name}"));
            }
        } else if let Some(t) = self.inductive_of(name) {
            if t != name && self.reserved.contains(t) {
                return Err(format!("unknown logical constant {name}"));
            }
            let own = self.inductive_params(t);
            if args.iter().take(own).any(|&u| u == 0) {
                return Err(format!("Prop as a level argument of {name}"));
            }
            let arity = own + usize::from(self.recursor_of(name).is_some() && !self.is_prop(t));
            if levels != arity {
                return Err(format!("wrong universe arity for {name}"));
            }
        } else {
            return Err(format!("unknown logical constant {name}"));
        }
        Ok(())
    }
    /// Take in a term made in the store outside the kernel (by Core, or
    /// held by a store below the kernel's): check it as [`Self::input`]
    /// checks a tree, and fill its tables. An interned node can predate
    /// reservation of a constructor. Only a successful read since the
    /// last reservation can stand in for visiting its children again.
    ///
    /// The variables in scope that it names must be those of `context`: a
    /// variable is taken at its word on its type and value, which were
    /// checked when the telescope took it in.
    fn check_scope(&self, id: Id, arity: u32) -> Result<()> {
        if self.needs(id).params > arity {
            return Err("undeclared level parameter".into());
        }
        Ok(())
    }

    fn take(&mut self, context: &Context, id: Id) -> Result<Id> {
        let id = self.take_node(context, id, &mut HashMap::default())?;
        self.open(context, id)
    }

    fn take_node(
        &mut self,
        context: &Context,
        id: Id,
        rewritten: &mut HashMap<Id, Id>,
    ) -> Result<Id> {
        if let Some(place) = id.place() {
            if self.read_back.get(place as usize) == Some(&true) {
                return Ok(id);
            }
            if let Some(&(length, telescope)) = self.read_open.get(&id)
                && context.ids.get(length as usize - 1) == Some(&telescope)
            {
                return Ok(id);
            }
        }
        if !rewritten.is_empty()
            && let Some(&out) = rewritten.get(&id)
        {
            return Ok(out);
        }
        let result = self.read_node(context, id, rewritten)?;
        // A noncanonical numeral can change every enclosing node. Never
        // return the original id on a later visit in that case.
        if result != id {
            // Preserve sharing even for a noncanonical numeral below a
            // repeated subgraph. Rewritten IDs belong only to this read.
            rewritten.insert(id, result);
        } else if let Some(place) = id.place() {
            match self.level(id) {
                0 => self.read_back.set(place as usize, true),
                // all of its variables were found among the first ones
                length => {
                    let telescope = context.ids[length as usize - 1];
                    self.read_open.insert(id, (length, telescope));
                }
            }
        }
        Ok(result)
    }

    fn read_node(
        &mut self,
        context: &Context,
        id: Id,
        rewritten: &mut HashMap<Id, Id>,
    ) -> Result<Id> {
        let Some(view) = self.store.kernel_view(id) else {
            return Err("a term of the logic that is not of the kernel".into());
        };
        let mut child = |id| self.take_node(context, id, rewritten);
        let node = match view {
            View::Sort { .. } | View::Bound { .. } => return Ok(id),
            View::Local { level, .. } => {
                return match context.variables.get(level as usize) {
                    Some(&variable) if variable == id => Ok(id),
                    _ => Err("unbound logical variable".into()),
                };
            }
            View::Constant { name, levels } => {
                let at = name.0 as usize;
                let arity = self.store.items(levels).len();
                if arity != 0 || self.read_names.get(at).copied().flatten() != Some(arity as u32) {
                    let text = self.store.name(name).to_owned();
                    self.check_constant(&text, self.store.items(levels))?;
                    self.keep_name(name, &text);
                    self.read_names.set(at, Some(arity as u32));
                }
                return Ok(self.constant_at(name, levels));
            }
            View::App { r#fn, args } => {
                let f = child(r#fn)?;
                let mut same = f == r#fn;
                let mut args = self.store.args(args);
                for arg in &mut args {
                    let read = self.take_node(context, *arg, rewritten)?;
                    same &= read == *arg;
                    *arg = read;
                }
                // Check every part, but only intern another call if
                // canonicalizing a numeral changed one of those parts.
                if !same || f.kind() == tag::APP || args.is_empty() {
                    return Ok(self.apps(f, &args));
                }
                self.fill_call(id, f, &args);
                return Ok(id);
            }
            View::Lam { domain, body } => Node::Lam(child(domain)?, child(body)?),
            View::Pi { domain, body } => Node::Pi(child(domain)?, child(body)?),
            View::LetE {
                r#type,
                value,
                body,
            } => Node::Let(child(r#type)?, child(value)?, child(body)?),
            View::Nat { value } => {
                let kept = |s: Sym| self.numerals.get(s.0 as usize).is_some_and(Option::is_some);
                if value.sym().is_none_or(kept) {
                    return Ok(id);
                }
                // a numeral written with leading zeros is the one without
                let digits = self.store.digits(value).into_owned();
                return self.nat(&digits);
            }
        };
        // a part taken in as another term (a numeral written otherwise)
        // makes this one another term too
        let same = match (&node, view) {
            (Node::Lam(a, b), View::Lam { domain, body })
            | (Node::Pi(a, b), View::Pi { domain, body }) => (*a, *b) == (domain, body),
            (
                Node::Let(a, b, c),
                View::LetE {
                    r#type,
                    value,
                    body,
                },
            ) => (*a, *b, *c) == (r#type, value, body),
            _ => true,
        };
        if !same {
            return Ok(self.intern(node));
        }
        if !self.taken(id) {
            self.fill(id, &node);
        }
        Ok(id)
    }
    /// That the variables in scope that `id`, a term the kernel has taken
    /// in or made, names are those of `context`.
    fn stands_under(&mut self, context: &Context, id: Id) -> Result<()> {
        let length = self.level(id);
        if length == 0 {
            return Ok(());
        }
        let Some(&telescope) = context.ids.get(length as usize - 1) else {
            return Err("unbound logical variable".into());
        };
        let here = Some(&(length, telescope));
        if self.stands.get(&id) == here || self.read_open.get(&id) == here {
            return Ok(());
        }
        match self.node(id) {
            Node::Local(level, ..) => {
                if context.variables[level as usize] != id {
                    return Err("unbound logical variable".into());
                }
            }
            Node::App(f, args) => {
                self.stands_under(context, f)?;
                for a in self.store.args(args) {
                    self.stands_under(context, a)?;
                }
            }
            Node::Lam(a, b) | Node::Pi(a, b) => {
                self.stands_under(context, a)?;
                self.stands_under(context, b)?;
            }
            Node::Let(t, v, b) => {
                self.stands_under(context, t)?;
                self.stands_under(context, v)?;
                self.stands_under(context, b)?;
            }
            Node::Sort(_) | Node::Bound(_) | Node::Constant(..) | Node::Nat(_) => {}
        }
        self.stands.insert(id, (length, telescope));
        Ok(())
    }
    fn input_shared(&mut self, t: &SharedTerm, level_params: u32) -> Result<Id> {
        if !t.is_stored() {
            let id = self.input(t)?;
            self.check_scope(id, level_params)?;
            return Ok(id);
        }
        let id = t.intern(&mut self.store)?;
        self.take(
            &Context {
                level_params,
                ..Default::default()
            },
            id,
        )
    }
    fn input(&mut self, t: &Term) -> Result<Id> {
        let node = match t {
            Term::Sort { level } => {
                let u = level.intern(&mut self.store)?;
                return self.sort(u);
            }
            Term::Bound { index } if *index < PAYLOADS => Node::Bound(*index),
            Term::Bound { .. } => return Err("binder index overflow".into()),
            Term::Constant { name, levels } => {
                let us = Level::intern_list(&mut self.store, levels)?;
                self.check_constant(name, &us)?;
                return Ok(self.mk_constant(name, &us));
            }
            Term::App { r#fn, arg } => {
                let (f, a) = (self.input(r#fn)?, self.input(arg)?);
                return Ok(self.app(f, a));
            }
            Term::Lam { domain, body } => Node::Lam(self.input(domain)?, self.input(body)?),
            Term::Pi { domain, body } => Node::Pi(self.input(domain)?, self.input(body)?),
            Term::LetE {
                r#type,
                value,
                body,
            } => Node::Let(self.input(r#type)?, self.input(value)?, self.input(body)?),
            Term::Nat { value } => return self.nat(value),
        };
        Ok(self.intern(node))
    }
    /// The numeral written `digits`.
    fn nat(&mut self, digits: &str) -> Result<Id> {
        let number = Some(digits).filter(|d| is_numeral(d));
        let number = number.and_then(|d| d.parse().ok());
        Ok(self.mk_nat(number.ok_or("invalid natural literal")?))
    }
    fn output(&self, e: Id) -> Term {
        match &self.node(e) {
            Node::Sort(level) => Term::Sort {
                level: Level::read(&self.store, *level),
            },
            Node::Bound(index) => Term::Bound { index: *index },
            Node::Local(..) => {
                panic!("a term with a variable in scope is closed before it goes out")
            }
            Node::Constant(name, levels) => Term::Constant {
                name: name.to_string(),
                levels: Level::read_list(&self.store, *levels),
            },
            Node::Nat(n) => Term::Nat {
                value: self.store.digits(*n).into_owned(),
            },
            Node::App(f, args) => {
                let args = self.store.args(*args).into_iter();
                args.fold(self.output(*f), |f, a| Term::App {
                    r#fn: Box::new(f),
                    arg: Box::new(self.output(a)),
                })
            }
            Node::Lam(a, b) => Term::Lam {
                domain: Box::new(self.output(*a)),
                body: Box::new(self.output(*b)),
            },
            Node::Pi(a, b) => Term::Pi {
                domain: Box::new(self.output(*a)),
                body: Box::new(self.output(*b)),
            },
            Node::Let(t, v, b) => Term::LetE {
                r#type: Box::new(self.output(*t)),
                value: Box::new(self.output(*v)),
                body: Box::new(self.output(*b)),
            },
        }
    }
    /// `e` as judgements are made of it: its bound variables beyond its own
    /// binders are the innermost ones of `context`.
    fn open(&mut self, context: &Context, e: Id) -> Result<Id> {
        self.check_scope(e, context.level_params)?;
        let binders = self.binders(e);
        let Some(outer) = context.variables.len().checked_sub(binders as usize) else {
            return Err("unbound logical variable".into());
        };
        self.instantiate(e, &context.variables[outer..])
    }
    /// A term from outside that stands under `context`.
    fn input_under(&mut self, context: &Context, t: &Term) -> Result<Id> {
        let e = self.input(t)?;
        self.open(context, e)
    }
    /// `e`, whose variables in scope are those of `context`, for outside.
    fn output_under(&mut self, context: &Context, e: Id) -> Result<Term> {
        let e = self.close(e, &context.variables, 0)?;
        Ok(self.output(e))
    }
    /// The way back from [`Self::instantiate`]: `e` under binders for
    /// `variables` (outermost first, of the levels from that of the first
    /// one on), each turned into the bound variable. `e` itself stands under
    /// `depth` more binders.
    fn close(&mut self, e: Id, variables: &[Id], depth: u32) -> Result<Id> {
        let Some(&first) = variables.first() else {
            return Ok(e);
        };
        let Node::Local(from, ..) = self.node(first) else {
            return Err("only a variable in scope can be bound".into());
        };
        if self.level(e) <= from {
            return Ok(e);
        }
        let list = variables
            .iter()
            .fold(Values::NONE, |list, &v| self.values.push(list, v));
        self.close_from(e, (variables, from, list), depth)
    }
    fn close_from(&mut self, e: Id, by: (&[Id], u32, Values), depth: u32) -> Result<Id> {
        let (variables, from, list) = by;
        if self.level(e) <= from {
            return Ok(e);
        }
        if let Some(&v) = self.closed_over.get(&(e, list, depth)) {
            return Ok(v);
        }
        let node = match self.node(e) {
            Node::Local(level, ..) => {
                // not below `from`: `e` names no higher level than its own
                let at = (level - from) as usize;
                if variables.get(at) != Some(&e) {
                    return Err("a variable went out of its scope".into());
                }
                let inner = (variables.len() - 1 - at) as u32;
                Node::Bound(index(inner.checked_add(depth))?)
            }
            Node::App(f, args) => {
                let out = self.map_call(f, args, |k, e| k.close_from(e, by, depth))?;
                self.closed_over.insert((e, list, depth), out);
                return Ok(out);
            }
            Node::Lam(a, b) => Node::Lam(
                self.close_from(a, by, depth)?,
                self.close_from(b, by, depth + 1)?,
            ),
            Node::Pi(a, b) => Node::Pi(
                self.close_from(a, by, depth)?,
                self.close_from(b, by, depth + 1)?,
            ),
            Node::Let(t, v, b) => Node::Let(
                self.close_from(t, by, depth)?,
                self.close_from(v, by, depth)?,
                self.close_from(b, by, depth + 1)?,
            ),
            other => other,
        };
        let out = self.intern(node);
        self.closed_over.insert((e, list, depth), out);
        Ok(out)
    }
    /// `e` with every variable of a `let` from level `from` on replaced by
    /// its value: what it is outside those `let`s.
    fn leave_lets(&mut self, e: Id, from: u32) -> Result<Id> {
        if self.level(e) <= from {
            return Ok(e);
        }
        if let Some(&v) = self.left.get(&(e, from)) {
            return Ok(v);
        }
        let out = match self.node(e) {
            Node::Local(_, _, Some(value)) => self.leave_lets(value, from)?,
            Node::Local(..) => return Err("a variable went out of its scope".into()),
            Node::App(f, args) => self.map_call(f, args, |k, e| k.leave_lets(e, from))?,
            Node::Lam(a, b) => {
                let node = Node::Lam(self.leave_lets(a, from)?, self.leave_lets(b, from)?);
                self.intern(node)
            }
            Node::Pi(a, b) => {
                let node = Node::Pi(self.leave_lets(a, from)?, self.leave_lets(b, from)?);
                self.intern(node)
            }
            Node::Let(t, v, b) => {
                let node = Node::Let(
                    self.leave_lets(t, from)?,
                    self.leave_lets(v, from)?,
                    self.leave_lets(b, from)?,
                );
                self.intern(node)
            }
            _ => e,
        };
        self.left.insert((e, from), out);
        Ok(out)
    }
    /// `e` under `amount` more binders, put in above its innermost `cutoff`.
    /// Variables in scope do not move: this is for terms that stand under
    /// binders as written, such as an inductive declaration's.
    fn shift(&mut self, e: Id, amount: u32, cutoff: u32) -> Result<Id> {
        if amount == 0 || cutoff >= self.binders(e) {
            return Ok(e);
        }
        if let Some(&v) = self.shifted.get(&(e, amount, cutoff)) {
            return Ok(v);
        }
        let node = match self.node(e) {
            Node::Bound(i) if i >= cutoff => Node::Bound(index(i.checked_add(amount))?),
            Node::App(f, args) => {
                let value = self.map_call(f, args, |k, e| k.shift(e, amount, cutoff))?;
                self.shifted.insert((e, amount, cutoff), value);
                return Ok(value);
            }
            Node::Lam(a, b) => Node::Lam(
                self.shift(a, amount, cutoff)?,
                self.shift(b, amount, cutoff + 1)?,
            ),
            Node::Pi(a, b) => Node::Pi(
                self.shift(a, amount, cutoff)?,
                self.shift(b, amount, cutoff + 1)?,
            ),
            Node::Let(t, v, b) => Node::Let(
                self.shift(t, amount, cutoff)?,
                self.shift(v, amount, cutoff)?,
                self.shift(b, amount, cutoff + 1)?,
            ),
            other => other,
        };
        let value = self.intern(node);
        self.shifted.insert((e, amount, cutoff), value);
        Ok(value)
    }
    /// `e`, under binders for `values` (outermost first, each a term of the
    /// place outside them all), with every one replaced by its value.
    fn instantiate(&mut self, e: Id, values: &[Id]) -> Result<Id> {
        if self.binders(e) == 0 {
            return Ok(e);
        }
        let list = values
            .iter()
            .fold(Values::NONE, |list, &v| self.values.push(list, v));
        self.put_values(e, values, list, 0)
    }
    /// Which of `count` arguments `e` returns as it is, where it is a function
    /// that takes that many and does only this, as one that reads a field of
    /// a struct does.
    fn picked(&mut self, e: Id, count: usize) -> Option<usize> {
        let (takes, bound) = match self.picks.get(&e) {
            Some(&known) => known,
            None => {
                let (mut body, mut takes) = (e, 0);
                while let Node::Lam(_, b) = self.node(body) {
                    body = b;
                    takes += 1;
                }
                let found = (takes, body.bound());
                self.picks.insert(e, found);
                found
            }
        };
        // the last argument is bound innermost
        let from_last = bound.filter(|b| *b < takes)? as usize;
        (takes as usize == count).then(|| count - 1 - from_last)
    }
    /// `e`, under the bodies of a chain of lets binding `values` (outermost
    /// first, each under the ones before it), with every bound name
    /// replaced by its value. The names before a value are put into it only
    /// when `e` comes to it: the type of a chain of proof steps names few of
    /// its lets, and a value with all of its names put in may be large.
    fn instantiate_lets(&mut self, e: Id, values: &[Id]) -> Result<Id> {
        if self.binders(e) == 0 {
            return Ok(e);
        }
        let mut before = Vec::with_capacity(values.len());
        let mut list = Values::LETS;
        for &v in values {
            before.push(list);
            list = self.values.push(list, v);
        }
        let put = Put {
            values,
            list,
            before: &before,
        };
        self.put(e, put, 0)
    }
    /// `e` at `depth` binders below the innermost of the binders for
    /// `values`, whose number is `list`: each name replaced by its value,
    /// outer indices lowered by the number of values, in one pass.
    fn put_values(&mut self, e: Id, values: &[Id], list: Values, depth: u32) -> Result<Id> {
        let put = Put {
            values,
            list,
            before: &[],
        };
        self.put(e, put, depth)
    }
    fn put(&mut self, e: Id, by: Put, depth: u32) -> Result<Id> {
        let values = by.values;
        if values.is_empty() || depth >= self.binders(e) {
            return Ok(e);
        }
        // A bound variable is a direct lookup. Its replacement already
        // shares the work of opening earlier lets, and shifting has its own
        // cache. Reserve the substitution table for compound terms.
        if let Some(i) = e.bound() {
            let outer = (i - depth) as usize;
            if outer >= values.len() {
                return Ok(self.store.bound(i - values.len() as u32));
            }
            let at = values.len() - 1 - outer;
            let value = match by.before.get(at) {
                None => values[at],
                Some(&list) => {
                    let outside = Put {
                        values: &values[..at],
                        list,
                        before: &by.before[..at],
                    };
                    self.put(values[at], outside, 0)?
                }
            };
            return self.shift(value, depth, 0);
        }
        if let Some(&v) = self.instantiated.get(&(e, by.list, depth)) {
            return Ok(v);
        }
        let node = match self.node(e) {
            Node::App(f, args) => {
                let out = self.map_call(f, args, |k, e| k.put(e, by, depth))?;
                self.instantiated.insert((e, by.list, depth), out);
                return Ok(out);
            }
            Node::Lam(a, b) => Node::Lam(self.put(a, by, depth)?, self.put(b, by, depth + 1)?),
            Node::Pi(a, b) => Node::Pi(self.put(a, by, depth)?, self.put(b, by, depth + 1)?),
            Node::Let(t, v, b) => Node::Let(
                self.put(t, by, depth)?,
                self.put(v, by, depth)?,
                self.put(b, by, depth + 1)?,
            ),
            other => other,
        };
        let out = self.intern(node);
        self.instantiated.insert((e, by.list, depth), out);
        Ok(out)
    }
    /// `e`, under a chain of lets binding `values`, and how many of them it
    /// is still under. A projection of a pair in sight is the part it names:
    /// the other part, and the values only it names, are then never put in.
    fn part_under_lets(&mut self, e: Id, values: &[Id]) -> (Id, usize) {
        let (mut e, mut under) = (e, values.len());
        loop {
            match self.node(e) {
                Node::Bound(i) if (i as usize) < under => {
                    under -= 1 + i as usize;
                    e = values[under];
                }
                Node::App(..) => {
                    let (head, args) = self.spine(e);
                    let at = match self.node(head) {
                        Node::Constant(n, _) if n == "PSigma.fst" => 2,
                        Node::Constant(n, _) if n == "PSigma.snd" => 3,
                        _ => return (e, under),
                    };
                    // the arguments of a projected function stay where they are
                    let &[_, _, whole] = args.as_slice() else {
                        return (e, under);
                    };
                    let (whole, within) = self.part_under_lets(whole, &values[..under]);
                    let (pair, parts) = self.spine(whole);
                    if parts.len() != 4
                        || !matches!(self.node(pair), Node::Constant(n, _) if n == "PSigma.mk")
                    {
                        return (e, under);
                    }
                    (e, under) = (parts[at], within);
                }
                _ => return (e, under),
            }
        }
    }
    fn constant(&mut self, name: &str) -> Id {
        self.mk_constant(name, &[])
    }
    /// The function that `e` calls and all its arguments, or `e` and none.
    fn spine(&self, e: Id) -> (Id, Ids) {
        self.store.spine(e)
    }
    /// The call of `f` with `args`, each of them and the function put
    /// through `to`, the function first.
    fn map_call(
        &mut self,
        f: Id,
        args: Args,
        mut to: impl FnMut(&mut Self, Id) -> Result<Id>,
    ) -> Result<Id> {
        let mut args = self.store.args(args);
        let f = to(self, f)?;
        for a in &mut args {
            *a = to(self, *a)?;
        }
        Ok(self.apps(f, &args))
    }
    fn whnf(&mut self, e: Id) -> Result<Id> {
        self.whnf_until(e, |_, _| false)
    }
    /// [`Self::whnf`], but for a term on the way that `stop` holds of, which
    /// is returned as it is.
    fn whnf_until(&mut self, e: Id, stop: fn(&Self, Id) -> bool) -> Result<Id> {
        if matches!(e.kind(), tag::SORT | tag::NAT | tag::LAM | tag::PI) {
            return Ok(e);
        }
        // before the cache, which may know the term in a form further on
        if stop(self, e) {
            return Ok(e);
        }
        let cache = if self.preserve_definitions {
            &self.comparison_normalized
        } else {
            &self.normalized
        };
        if let Some(&v) = cache.get(&e) {
            return Ok(v);
        }
        let mut value = e;
        loop {
            if stop(self, value) {
                return Ok(value);
            }
            let next = match self.node(value) {
                Node::Let(..) => {
                    let (mut values, mut body) = (vec![], value);
                    while let Node::Let(_, v, b) = self.node(body) {
                        values.push(v);
                        body = b;
                    }
                    let (body, under) = self.part_under_lets(body, &values);
                    Some(self.instantiate_lets(body, &values[..under])?)
                }
                Node::Bound(_) => return Err("unbound logical variable".into()),
                Node::Local(_, _, value) => value,
                Node::Constant(n, _) if n == "Nat.zero" => Some(self.mk_nat(BigUint::zero())),
                Node::Constant(n, us) => {
                    self.read_in(&n)?;
                    let value = self
                        .definitions
                        .get(n.as_str())
                        .filter(|d| !d.opaque && !self.preserve_definitions)
                        .map(|d| (d.value, d.params));
                    match value {
                        Some((v, 0)) => Some(v),
                        Some((v, _)) => Some(self.at_levels(v, us)?),
                        None => None,
                    }
                }
                Node::App(..) => self.whnf_app(value)?,
                Node::Sort(_) | Node::Lam(..) | Node::Pi(..) | Node::Nat(_) => None,
            };
            match next {
                Some(n) if n != value => value = n,
                _ => break,
            }
        }
        let cache = if self.preserve_definitions {
            &mut self.comparison_normalized
        } else {
            &mut self.normalized
        };
        cache.insert(e, value);
        Ok(value)
    }
    /// `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor` or `Nat.xor` of two
    /// numerals, computed natively, when the admitted definition is the
    /// prelude's (`Admitted::native`): the same value its unfolding reaches,
    /// in one step. `n / 0` is `0` and `n % 0` is `n`.
    fn native_quotient(&mut self, head: Id, args: &[Id]) -> Result<Option<Id>> {
        let Node::Constant(name, _) = self.node(head) else {
            return Ok(None);
        };
        if args.len() != 2
            || !matches!(
                name.as_str(),
                "Nat.div" | "Nat.mod" | "Nat.land" | "Nat.lor" | "Nat.xor"
            )
            || !self
                .definitions
                .get(name.as_str())
                .is_some_and(|d| d.native)
        {
            return Ok(None);
        }
        let a = self.whnf(args[0])?;
        let b = self.whnf(args[1])?;
        let (Node::Nat(a), Node::Nat(b)) = (self.node(a), self.node(b)) else {
            return Ok(None);
        };
        let (a, b): (&BigUint, &BigUint) = (&self.number(a), &self.number(b));
        let v = match (name.as_str(), b.is_zero()) {
            ("Nat.land", _) => a & b,
            ("Nat.lor", _) => a | b,
            ("Nat.xor", _) => a ^ b,
            ("Nat.div", true) => BigUint::zero(),
            ("Nat.div", false) => a / b,
            (_, true) => a.clone(),
            _ => a % b,
        };
        Ok(Some(self.mk_nat(v)))
    }
    /// Whether `e` applies a constructor of `List` or a list operation that
    /// [`Self::native_element`] looks through.
    fn is_list_form(&self, e: Id) -> bool {
        let (head, args) = self.spine(e);
        let Node::Constant(name, _) = self.node(head) else {
            return false;
        };
        match name.as_str() {
            "List.Cons" => args.len() == 3,
            "List.modify" => args.len() == 4 && self.is_native_list(&name),
            "List.replicate" | "List.take" | "List.drop" => {
                args.len() == 3 && self.is_native_list(&name)
            }
            _ => false,
        }
    }
    fn is_native_list(&self, name: &str) -> bool {
        self.definitions.get(name).is_some_and(|d| d.list_operation)
    }
    /// `List.get T l i h` for a numeral `i`, where `l` is written out down to
    /// the element, when the admitted definitions are the prelude's: the same
    /// value its unfolding reaches, without a term for each cell on the way.
    ///
    /// It goes from the last operation on the list to the first, and follows
    /// where the element at `i` comes from:
    ///
    /// | List | Its element at `i` |
    /// |---|---|
    /// | `Cons x r` | `x` at `0`, else that of `r` at `i - 1` |
    /// | `modify l j f` | `f` of that of `l` at `i` if `j = i`, else that of `l` at `i` |
    /// | `replicate n v` | `v` if `i < n` |
    /// | `take n l` | that of `l` at `i` if `i < n` |
    /// | `drop n l` | that of `l` at `n + i` |
    ///
    /// Anything else, such as a list variable or an index that is no numeral,
    /// is left to the unfolding.
    fn native_element(&mut self, head: Id, args: &[Id]) -> Result<Option<Id>> {
        let Node::Constant(name, _) = self.node(head) else {
            return Ok(None);
        };
        if name.as_str() != "List.get" || args.len() < 4 {
            return Ok(None);
        }
        for operation in prelude::LIST_OPERATIONS {
            self.read_in(operation)?;
        }
        if !self.is_native_list(&name) {
            return Ok(None);
        }
        // as unfolding does, which looks at the index of a written list only
        let mut list = self.whnf_until(args[1], Self::is_list_form)?;
        if !self.is_list_form(list) {
            return Ok(None);
        }
        let Some(mut at) = self.known_number(args[2])? else {
            return Ok(None);
        };
        // the functions written over the element, the last one first
        let mut over = vec![];
        let element = loop {
            list = self.whnf_until(list, Self::is_list_form)?;
            if !self.is_list_form(list) {
                return Ok(None);
            }
            let (head, parts) = self.spine(list);
            let Node::Constant(name, _) = self.node(head) else {
                return Ok(None);
            };
            match name.as_str() {
                "List.Cons" => {
                    if at.is_zero() {
                        break parts[1];
                    }
                    at -= 1u32;
                    list = parts[2];
                }
                "List.modify" => {
                    let Some(writes) = self.writes(list)? else {
                        return Ok(None);
                    };
                    let write = at.to_u64().and_then(|at| writes.at(at));
                    let Some(write) = write else {
                        list = writes.base;
                        continue;
                    };
                    let (_, parts) = self.spine(write);
                    let f = self.whnf(parts[3])?;
                    // A value written past the end is not in the list.
                    if let Node::Lam(_, body) = self.node(f)
                        && self.binders(body) == 0
                        && self.is_longer(parts[1], &at)?
                    {
                        break body;
                    }
                    over.push(f);
                    list = parts[1];
                }
                "List.replicate" => {
                    if self.known_number(parts[1])?.is_none_or(|n| n <= at) {
                        return Ok(None);
                    }
                    break parts[2];
                }
                "List.take" => {
                    if self.known_number(parts[1])?.is_none_or(|n| n <= at) {
                        return Ok(None);
                    }
                    list = parts[2];
                }
                _ => {
                    let Some(n) = self.known_number(parts[1])? else {
                        return Ok(None);
                    };
                    at += n;
                    list = parts[2];
                }
            }
        };
        let mut element = element;
        while let Some(f) = over.pop() {
            element = self.apps(f, &[element]);
        }
        Ok(Some(self.apps(element, &args[4..])))
    }
    /// The writes that made `list`, a call of `List.modify`, down to the first
    /// list that is no write at a known index; `None` where that is `list`.
    fn writes(&mut self, mut list: Id) -> Result<Option<writes::Writes>> {
        let mut over = vec![];
        let mut writes = loop {
            if let Some(known) = self.writes.get(&list) {
                break known.clone();
            }
            let (head, parts) = self.spine(list);
            let written = matches!(self.node(head), Node::Constant(n, _) if n == "List.modify");
            let index = match written && self.is_list_form(list) {
                true => self.known_number(parts[2])?.and_then(|i| i.to_u64()),
                false => None,
            };
            let Some(index) = index else {
                break writes::Writes::none(list);
            };
            over.push((list, index));
            list = self.whnf_until(parts[1], Self::is_list_form)?;
        };
        if over.is_empty() && writes.base == list {
            return Ok(None);
        }
        while let Some((list, index)) = over.pop() {
            writes = writes.then(index, list);
            self.writes.insert(list, writes.clone());
        }
        Ok(Some(writes))
    }
    /// The value of `e`, where it is a numeral.
    fn known_number(&mut self, e: Id) -> Result<Option<BigUint>> {
        let e = self.whnf(e)?;
        Ok(match self.node(e) {
            Node::Nat(n) => Some(self.number(n).into_owned()),
            _ => None,
        })
    }
    /// Whether `list` is known to have an element at `at`.
    fn is_longer(&mut self, list: Id, at: &BigUint) -> Result<bool> {
        // To a power of two, at least twice as far as asked. When each index
        // in turn is asked for in a list that one more write gave, most ask
        // equally far, and the length of the list before the write is kept.
        let far = BigUint::from(1u32) << (at.bits() + 1);
        Ok(self.length_up_to(list, far)? > *at)
    }
    /// How many elements `list` is known to have. It stops looking at `far`,
    /// since the rest of the list may be long or take long to compute. What it
    /// finds for the lists on the way is kept ([`Kernel::lengths`]).
    fn length_up_to(&mut self, mut list: Id, mut far: BigUint) -> Result<BigUint> {
        let mut over = vec![];
        let mut length = loop {
            if far.is_zero() {
                break BigUint::zero();
            }
            if let Some(&(n, all)) = self.lengths.get(&list) {
                let n = self.known_number(n)?.unwrap_or_default();
                if all || n >= far {
                    break n;
                }
            }
            let form = self.whnf_until(list, Self::is_list_form)?;
            if !self.is_list_form(form) {
                break BigUint::zero();
            }
            let (head, parts) = self.spine(form);
            let Node::Constant(name, _) = self.node(head) else {
                break BigUint::zero();
            };
            if name.as_str() == "List.replicate" {
                break self.known_number(parts[1])?.unwrap_or_default();
            }
            let cut = match name.as_str() {
                "List.take" | "List.drop" => match self.known_number(parts[1])? {
                    Some(n) => n,
                    None => break BigUint::zero(),
                },
                _ => BigUint::zero(),
            };
            let asked = far.clone();
            let inner = match name.as_str() {
                "List.modify" => parts[1],
                _ => parts[2],
            };
            match name.as_str() {
                "List.Cons" => far -= 1u32,
                "List.take" => far = far.min(cut.clone()),
                "List.drop" => far += &cut,
                _ => {}
            }
            over.push((list, name, cut, asked));
            list = inner;
        };
        while let Some((list, name, cut, asked)) = over.pop() {
            length = match name.as_str() {
                "List.Cons" => length + 1u32,
                "List.take" => length.min(cut),
                "List.drop" if length > cut => length - cut,
                "List.drop" => BigUint::zero(),
                _ => length,
            };
            let kept = self.mk_nat(length.clone());
            self.lengths.insert(list, (kept, length < asked));
        }
        Ok(length)
    }
    /// One step of a call: its function, where that reduces to nested ones,
    /// with as many arguments put into the body as it takes, in one pass; or
    /// a primitive's reduction.
    fn whnf_app(&mut self, value: Id) -> Result<Option<Id>> {
        let (head, args) = self.spine(value);
        if !self.unfold_native
            && let Some(quotient) = self.native_quotient(head, &args)?
        {
            return Ok(Some(quotient));
        }
        if !self.unfold_native
            && !self.preserve_definitions
            && let Some(element) = self.native_element(head, &args)?
        {
            return Ok(Some(element));
        }
        let function = self.whnf(head)?;
        let (mut body, mut taken) = (function, 0);
        while taken < args.len()
            && let Node::Lam(_, b) = self.node(body)
        {
            body = b;
            taken += 1;
        }
        if taken > 0 {
            let applied = self.instantiate(body, &args[..taken])?;
            return Ok(Some(self.apps(applied, &args[taken..])));
        }
        if function != head {
            return Ok(Some(self.apps(function, &args)));
        }
        self.reduce_primitive(head, &args)
    }
    /// The `t` of `Nat.succ t` and of `Nat.add t n` for a numeral `n`, as
    /// written.
    fn under_units(&self, e: Id) -> Option<Id> {
        let (head, args) = self.spine(e);
        let Node::Constant(name, _) = self.node(head) else {
            return None;
        };
        match (name.as_str(), args.as_slice()) {
            ("Nat.succ", &[t]) => Some(t),
            ("Nat.add", &[t, n]) if matches!(self.node(n), Node::Nat(_)) => Some(t),
            _ => None,
        }
    }
    /// [`Self::whnf`] of `e`, which a numeral is added to. The length of a
    /// list computes to `t + 1`, where `t` computes to `u + 1`, once for each
    /// element. They are reduced from the last one out, so that each finds
    /// the one under it reduced and the stack does not grow with their
    /// number.
    fn whnf_summand(&mut self, e: Id) -> Result<Id> {
        let mut waiting = vec![];
        let mut under = e;
        while let sum = self.whnf_until(under, |k, t| k.under_units(t).is_some())?
            && let Some(t) = self.under_units(sum)
            && !self.sum_or_product_never_numeral(t)?
        {
            waiting.push(under);
            under = t;
        }
        while let Some(e) = waiting.pop() {
            self.whnf(e)?;
        }
        self.whnf(e)
    }
    /// Constructor view of a well-typed natural, including open successors.
    fn natural_constructor(&mut self, value: Id) -> Result<Option<Option<Id>>> {
        let value = self.whnf(value)?;
        match self.node(value) {
            Node::Nat(Numeral::ZERO) => Ok(Some(None)),
            Node::Nat(n) => {
                let pred = &*self.number(n) - BigUint::one();
                Ok(Some(Some(self.mk_nat(pred))))
            }
            Node::App(f, args) if matches!(self.node(f),Node::Constant(n,_) if n == "Nat.succ") => {
                Ok(Some(Some(self.store.args(args)[0])))
            }
            _ => Ok(None),
        }
    }
    /// `e` as `t + n` for a numeral `n`, as written: through `Nat.succ` and
    /// `Nat.add` of a numeral.
    fn offset(&self, mut e: Id) -> (Id, BigUint) {
        let mut n = BigUint::zero();
        loop {
            let (head, args) = self.spine(e);
            let Node::Constant(name, _) = self.node(head) else {
                return (e, n);
            };
            match (name.as_str(), args.as_slice()) {
                ("Nat.succ", [t]) => {
                    n += 1u32;
                    e = *t;
                }
                ("Nat.add", [t, k]) => match self.node(*k) {
                    Node::Nat(k) => {
                        n += &*self.number(k);
                        e = *t;
                    }
                    _ => return (e, n),
                },
                _ => return (e, n),
            }
        }
    }
    /// `e` as `n` units of `Nat.succ` over `t`, or over `0` for `None`: a
    /// numeral, or [`Self::offset`].
    fn units(&self, e: Id) -> (Option<Id>, BigUint) {
        match self.node(e) {
            Node::Nat(n) => (None, self.number(n).into_owned()),
            _ => {
                let (t, n) = self.offset(e);
                (Some(t), n)
            }
        }
    }
    /// `n` units over `t`, as [`Self::units`] reads them.
    fn over(&mut self, t: Option<Id>, n: BigUint) -> Id {
        match t {
            Some(t) => self.add_numeral(t, n),
            None => self.mk_nat(n),
        }
    }
    /// `e` as `t - n` for a numeral `n`, as written: through `Nat.pred` and
    /// `Nat.sub` of a numeral.
    fn pred_offset(&self, mut e: Id) -> (Id, BigUint) {
        let mut n = BigUint::zero();
        loop {
            let (head, args) = self.spine(e);
            let Node::Constant(name, _) = self.node(head) else {
                return (e, n);
            };
            match (name.as_str(), args.as_slice()) {
                ("Nat.pred", [t]) => {
                    n += 1u32;
                    e = *t;
                }
                ("Nat.sub", [t, k]) => match self.node(*k) {
                    Node::Nat(k) => {
                        n += &*self.number(k);
                        e = *t;
                    }
                    _ => return (e, n),
                },
                _ => return (e, n),
            }
        }
    }
    fn sub_numeral(&mut self, t: Id, n: BigUint) -> Id {
        if n.is_zero() {
            return t;
        }
        let sub = self.constant("Nat.sub");
        let n = self.mk_nat(n);
        self.apps(sub, &[t, n])
    }
    fn add_numeral(&mut self, t: Id, n: BigUint) -> Id {
        if n.is_zero() {
            return t;
        }
        let add = self.constant("Nat.add");
        let n = self.mk_nat(n);
        self.apps(add, &[t, n])
    }
    /// `e` is a sum or a product that does not reduce to a numeral, read off
    /// its operands. A sum is a numeral only when both operands are; a
    /// product is one only when both are, or when the second is `0`.
    fn sum_or_product_never_numeral(&mut self, e: Id) -> Result<bool> {
        let (head, args) = self.spine(e);
        let (Node::Constant(name, _), [a, b]) = (self.node(head), args.as_slice()) else {
            return Ok(false);
        };
        if !matches!(name.as_str(), "Nat.add" | "Nat.mul") {
            return Ok(false);
        }
        let b = self.whnf(*b)?;
        match self.node(b) {
            Node::Nat(Numeral::ZERO) if name == "Nat.mul" => Ok(false),
            Node::Nat(_) => {
                let a = self.whnf(*a)?;
                Ok(!matches!(self.node(a), Node::Nat(_)))
            }
            _ => Ok(true),
        }
    }
    /// The operands of `x * k` are such that `x` does not reduce to a numeral
    /// and `k` has a unit to take off, as written: a numeral other than `0`,
    /// or `t + n`.
    fn open_multiple(&mut self, operands: &[Id]) -> Result<bool> {
        let &[x, k] = operands else {
            return Ok(false);
        };
        if self.units(k).1.is_zero() {
            return Ok(false);
        }
        let x = self.whnf(x)?;
        Ok(!matches!(self.node(x), Node::Nat(_)))
    }
    /// `e` is `Nat.sub a n` where `a` reduces to neither a numeral nor a
    /// successor.
    fn difference_of_stuck(&mut self, e: Id) -> Result<bool> {
        let (head, args) = self.spine(e);
        if args.len() != 2 || !matches!(self.node(head), Node::Constant(n, _) if n == "Nat.sub") {
            return Ok(false);
        }
        Ok(self.natural_constructor(args[0])?.is_none())
    }
    fn reduce_primitive(&mut self, head: Id, args: &[Id]) -> Result<Option<Id>> {
        let Node::Constant(name, levels) = self.node(head) else {
            return Ok(None);
        };
        if let Some(reduced) = self.reduce_recursor(head, &name, args)? {
            return Ok(Some(reduced));
        }
        if let Some(reduced) = self.reduce_projection(&name, args)? {
            return Ok(Some(reduced));
        }
        // Constructor numerals share one canonical representation.
        // Whether a sum or a product is one is read off its operands. It is
        // not reduced to find out: that would take a frame per unit of `n`
        // in `x + n` and in `(x + 1) * n`.
        if name == "Nat.succ" && args.len() == 1 && !self.sum_or_product_never_numeral(args[0])? {
            let a = self.whnf_summand(args[0])?;
            if let Node::Nat(n) = self.node(a) {
                let next = &*self.number(n) + BigUint::one();
                return Ok(Some(self.mk_nat(next)));
            }
        }
        // `x - n` with `x` neither a numeral nor a successor is `n` units
        // of `Nat.pred` over `x`, never a constructor: not reduced to find
        // out, for the same reason.
        if name == "Nat.pred"
            && args.len() == 1
            && !self.difference_of_stuck(args[0])?
            && let Some(constructor) = self.natural_constructor(args[0])?
        {
            return Ok(Some(match constructor {
                Some(pred) => pred,
                None => self.mk_nat(BigUint::zero()),
            }));
        }
        if ["Nat.add", "Nat.mul", "Nat.sub"].contains(&name.as_str()) && args.len() == 2 {
            let b = self.whnf(args[1])?;
            if matches!(self.node(b), Node::Nat(Numeral::ZERO)) {
                return Ok(Some(if name == "Nat.mul" {
                    self.mk_nat(BigUint::zero())
                } else {
                    args[0]
                }));
            }
            // Both rules recurse on the second operand, so the first is
            // reduced only to compute two numerals: when the second is
            // stuck, nothing applies, whatever the first is.
            let a = if !matches!(self.node(b), Node::Nat(_)) {
                args[0]
            } else if name == "Nat.add" {
                self.whnf_summand(args[0])?
            } else {
                self.whnf(args[0])?
            };
            if let (Node::Nat(a), Node::Nat(b)) = (self.node(a), self.node(b)) {
                let (a, b): (&BigUint, &BigUint) = (&self.number(a), &self.number(b));
                let v = match name.as_str() {
                    "Nat.add" => a + b,
                    "Nat.mul" => a * b,
                    _ => {
                        if a >= b {
                            a - b
                        } else {
                            BigUint::zero()
                        }
                    }
                };
                return Ok(Some(self.mk_nat(v)));
            }
            // All three recurse on their second argument. For an open suffix
            // t + n, take its n units in one step. This is the defining
            // reduction on both sides: a + (t + n) and (a + t) + n both
            // reduce to succ^n (a + t), a - (t + n) and (a - t) - n to
            // pred^n (a - t), and c * (t + n) and c * t + c * n for a
            // numeral c to succ^(c * n) (c * t).
            if !matches!(self.node(b), Node::Nat(_)) {
                let (base, offset) = self.offset(b);
                if offset > BigUint::one() {
                    let inner = self.apps(head, &[args[0], base]);
                    if name == "Nat.add" {
                        return Ok(Some(self.add_numeral(inner, offset)));
                    }
                    if name == "Nat.sub" {
                        return Ok(Some(self.sub_numeral(inner, offset)));
                    }
                    let a = self.whnf(args[0])?;
                    if let Node::Nat(c) = self.node(a) {
                        let units = &*self.number(c) * offset;
                        return Ok(Some(self.add_numeral(inner, units)));
                    }
                }
            }
            // Nat.sub (succ a) (succ b) reduces to Nat.sub a b.
            // Cancel a numeral suffix in one step. Otherwise subtracting
            // a machine-width bound from an open sum can create one
            // pending Nat.pred per unit before reaching the open base.
            if name == "Nat.sub"
                && let Node::Nat(n) = self.node(b)
            {
                let (base, offset) = self.offset(a);
                if !offset.is_zero() {
                    let n = self.number(n).into_owned();
                    return Ok(Some(if offset >= n {
                        self.add_numeral(base, offset - n)
                    } else {
                        self.sub_numeral(base, n - offset)
                    }));
                }
            }
            if let Some(Some(pred)) = self.natural_constructor(b)? {
                let recursive = self.apps(head, &[args[0], pred]);
                let value = if name == "Nat.add" {
                    let succ = self.constant("Nat.succ");
                    self.app(succ, recursive)
                } else if name == "Nat.mul" {
                    let add = self.constant("Nat.add");
                    self.apps(add, &[recursive, args[0]])
                } else {
                    let pred = self.constant("Nat.pred");
                    self.app(pred, recursive)
                };
                return Ok(Some(value));
            }
        }
        if name == "Lin.ok" && args.len() == 2 {
            let (s, c) = (self.whnf(args[0])?, self.whnf(args[1])?);
            if let (Node::Nat(s), Node::Nat(c)) = (self.node(s), self.node(c)) {
                let ok = linear::ok(&self.store.digits(s), &self.store.digits(c));
                return Ok(Some(self.constant(if ok {
                    "Bool.true"
                } else {
                    "Bool.false"
                })));
            }
        }
        if name == "Lin.Holds" && args.len() == 1 {
            let s = self.whnf(args[0])?;
            if let Node::Nat(s) = self.node(s) {
                let digits = self.store.digits(s).into_owned();
                return Ok(Some(self.linear_statement(&digits)));
            }
        }
        // The deciders of equality and order: on numerals they compute, as
        // in Lean's kernel; on constructors they take Lean's defining
        // equations (`beq 0 0 = true`, `beq 0 (n+1) = beq (n+1) 0 = false`,
        // `beq (n+1) (m+1) = beq n m`; `ble 0 m = true`, `ble (n+1) 0 =
        // false`, `ble (n+1) (m+1) = ble n m`).
        if matches!(name.as_str(), "Nat.beq" | "Nat.ble") && args.len() == 2 {
            let a = self.whnf(args[0])?;
            let b = self.whnf(args[1])?;
            let bool_ = |k: &mut Self, yes: bool| {
                Ok(Some(k.constant(if yes {
                    "Bool.true"
                } else {
                    "Bool.false"
                })))
            };
            if let (Node::Nat(x), Node::Nat(y)) = (self.node(a), self.node(b)) {
                let yes = if name == "Nat.beq" {
                    x == y
                } else {
                    self.number(x) <= self.number(y)
                };
                return bool_(self, yes);
            }
            let beq = name == "Nat.beq";
            let ca = self.natural_constructor(a)?;
            if !beq && ca == Some(None) {
                return bool_(self, true);
            }
            let cb = self.natural_constructor(b)?;
            match (ca, cb) {
                (Some(None), Some(None)) => return bool_(self, true),
                (Some(None), Some(Some(_))) => return bool_(self, false),
                (Some(Some(_)), Some(None)) => return bool_(self, false),
                (Some(Some(_)), Some(Some(_))) => {
                    // The last equation once for each unit both sides have,
                    // in one step: a bound can be any machine integer.
                    let (t, j) = self.units(a);
                    let (u, k) = self.units(b);
                    let m = (&j).min(&k).clone();
                    let a = self.over(t, j - &m);
                    let b = self.over(u, k - &m);
                    return Ok(Some(self.apps(head, &[a, b])));
                }
                _ => {}
            }
        }
        if matches!(name.as_str(), "PSigma.fst" | "PSigma.snd") && args.len() >= 3 {
            let pair = self.whnf(args[2])?;
            let (constructor, fields) = self.spine(pair);
            if matches!(self.node(constructor),Node::Constant(n,_) if n == "PSigma.mk")
                && fields.len() == 4
            {
                return Ok(Some(self.apps(
                    fields[if name == "PSigma.fst" { 2 } else { 3 }],
                    &args[3..],
                )));
            }
        }
        if name == "Eq.rec" && args.len() >= 6 {
            let proof = self.whnf(args[5])?;
            let (constructor, fields) = self.spine(proof);
            let refl = matches!(self.node(constructor),Node::Constant(n,_) if n == "Eq.refl")
                && fields.len() == 2;
            // Lean's proof irrelevance also permits K reduction when both
            // endpoints are definitionally equal, including eta and proof
            // irrelevance, even if the equality proof is opaque.
            if refl || self.equal(args[1], args[4])? {
                return Ok(Some(self.apps(args[3], &args[6..])));
            }
        }
        if name == "Nat.le.rec" && args.len() >= 6 {
            let proof = self.whnf(args[5])?;
            let (constructor, fields) = self.spine(proof);
            if matches!(self.node(constructor),Node::Constant(n,_) if n == "Nat.le.refl")
                && fields.len() == 1
            {
                return Ok(Some(self.apps(args[2], &args[6..])));
            }
            if matches!(self.node(constructor),Node::Constant(n,_) if n == "Nat.le.step")
                && fields.len() == 3
            {
                let rec = self.apps(
                    head,
                    &[args[0], args[1], args[2], args[3], fields[1], fields[2]],
                );
                let value = self.apps(args[3], &[fields[1], fields[2], rec]);
                return Ok(Some(self.apps(value, &args[6..])));
            }
        }
        if name == "PUnit.rec" && args.len() >= 3 {
            let value = self.whnf(args[2])?;
            // Lean's singleton record eta exposes the constructor for data
            // PUnit. Its Prop instance has proof irrelevance, but a neutral
            // proof does not trigger this data-recursion reduction.
            if self.levels(levels)[1] > 0
                || matches!(self.node(value), Node::Constant(n, _) if n == "PUnit.unit")
            {
                return Ok(Some(self.apps(args[1], &args[3..])));
            }
        }
        if name == "Int.rec" && args.len() >= 4 {
            let integer = self.whnf(args[3])?;
            let (constructor, fields) = self.spine(integer);
            if let [magnitude] = fields.as_slice() {
                let branch = match self.node(constructor) {
                    Node::Constant(n, _) if n == "Int.ofNat" => Some(args[1]),
                    Node::Constant(n, _) if n == "Int.negSucc" => Some(args[2]),
                    _ => None,
                };
                if let Some(branch) = branch {
                    let result = self.apps(branch, &[*magnitude]);
                    return Ok(Some(self.apps(result, &args[4..])));
                }
            }
        }
        if name == "Bool.rec" && args.len() >= 4 {
            let value = self.whnf(args[3])?;
            let chosen = match self.node(value) {
                Node::Constant(n, _) if n == "Bool.false" => Some(args[1]),
                Node::Constant(n, _) if n == "Bool.true" => Some(args[2]),
                _ => None,
            };
            if let Some(v) = chosen {
                return Ok(Some(self.apps(v, &args[4..])));
            }
        }
        if name == "Nat.rec"
            && args.len() >= 4
            && let Some(constructor) = self.natural_constructor(args[3])?
        {
            let reduced = if let Some(predecessor) = constructor {
                let rec = self.constant_at(name.sym, levels);
                let rec = self.apps(rec, &[args[0], args[1], args[2], predecessor]);
                self.apps(args[2], &[predecessor, rec])
            } else {
                args[1]
            };
            return Ok(Some(self.apps(reduced, &args[4..])));
        }
        Ok(None)
    }
    fn primitive_type(&mut self, n: &str, levels: &[u32]) -> Result<Id> {
        let key = (n.to_string(), levels.to_vec());
        if let Some(&id) = self.primitive_types.get(&key) {
            return Ok(id);
        }
        let t = prelude::signature_in(&mut self.store, n, levels)?;
        let ty = self.input(&t)?;
        self.primitive_types.insert(key, ty);
        Ok(ty)
    }
    fn infer(&mut self, e: Id) -> Result<Id> {
        if let Some(ty) = self.type_of_variable(e) {
            return Ok(ty);
        }
        let key = (e, self.preserve_definitions);
        if let Some(&ty) = self.inferred.get(&key) {
            return Ok(ty);
        }
        let ty = self.type_uncached(e, true)?;
        self.inferred.insert(key, ty);
        Ok(ty)
    }
    /// The type that `e` was given, if it is a variable in scope.
    fn type_of_variable(&self, e: Id) -> Option<Id> {
        if e.kind() == tag::LOCAL
            && let Node::Local(_, ty, _) = self.node(e)
        {
            Some(ty)
        } else {
            None
        }
    }
    /// The type of `e`, which is known to have one: `infer`
    /// without its checks. No argument, annotation or `let` value is
    /// compared with the type it is to have, so a large proof given to a
    /// function is not read. Of a term that has no type, the answer means
    /// nothing.
    fn known_type(&mut self, e: Id) -> Result<Id> {
        if let Some(ty) = self.type_of_variable(e) {
            return Ok(ty);
        }
        let key = (e, self.preserve_definitions);
        if let Some(&ty) = self.inferred.get(&key) {
            return Ok(ty);
        }
        if let Some(&ty) = self.known_types.get(&key) {
            return Ok(ty);
        }
        let ty = self.type_uncached(e, false)?;
        self.known_types.insert(key, ty);
        Ok(ty)
    }
    /// [`Self::infer`] or, not to `check`, [`Self::known_type`].
    fn type_of(&mut self, e: Id, check: bool) -> Result<Id> {
        if check {
            self.infer(e)
        } else {
            self.known_type(e)
        }
    }
    /// The type of an application. To `check` it, each argument's type is
    /// compared with its parameter's, left to right. The arguments are put
    /// into the types that follow in one pass each: putting in one argument
    /// at a time would rewrite the rest of the function's type once for
    /// every argument before it.
    fn type_of_app(&mut self, e: Id, check: bool) -> Result<Id> {
        let (head, args) = self.spine(e);
        // the function's type, under the parameters of `args[put..i]`, whose
        // number is `list`
        let mut ft = self.type_of(head, check)?;
        let mut put = 0;
        let mut list = Values::NONE;
        for (i, &a) in args.iter().enumerate() {
            if !matches!(self.node(ft), Node::Pi(..)) {
                ft = self.put_values(ft, &args[put..i], list, 0)?;
                ft = self.whnf(ft)?;
                put = i;
                list = Values::NONE;
            }
            let Node::Pi(domain, body) = self.node(ft) else {
                return Err("application of a non-function".into());
            };
            if check {
                let domain = self.put_values(domain, &args[put..i], list, 0)?;
                let at = self.infer(a)?;
                if !self.equal(at, domain)? {
                    // which kind of argument, for the diagnostic only
                    return Err(if self.sort_of(domain)? == 0 {
                        WRONG_PROOF.into()
                    } else {
                        WRONG_ARGUMENT.into()
                    });
                }
            }
            ft = body;
            // A closed remainder cannot refer to any argument checked
            // so far. Later parameters may still depend on one another.
            if self.binders(body) == 0 {
                put = i + 1;
                list = Values::NONE;
            } else {
                list = self.values.push(list, a);
            }
        }
        self.put_values(ft, &args[put..], list, 0)
    }

    fn type_uncached(&mut self, e: Id, check: bool) -> Result<Id> {
        let out = match self.node(e) {
            Node::Sort(u) => {
                let v = self.store.level_succ(u)?;
                self.sort(v)?
            }
            Node::Bound(_) => return Err("unbound logical variable".into()),
            Node::Local(_, ty, _) => ty,
            Node::Constant(n, us) => {
                self.read_in(&n)?;
                if let Some(d) = self.definitions.get(n.as_str()) {
                    let ty = d.ty;
                    if d.params == 0 {
                        ty
                    } else {
                        self.at_levels(ty, us)?
                    }
                } else if let Some(ty) = self.inductive_constant_type(&n, &self.levels(us))? {
                    ty
                } else {
                    self.primitive_type(&n, &self.levels(us))?
                }
            }
            Node::Nat(_) => self.constant("Nat"),
            Node::App(..) => self.type_of_app(e, check)?,
            Node::Lam(..) => self.type_of_lam(e, check)?,
            Node::Pi(..) => self.type_of_pi(e, check)?,
            Node::Let(..) => self.type_of_let(e, check)?,
        };
        Ok(out)
    }
    /// The type of nested functions, whose binders are entered together: the
    /// variables are put into the body in one pass, and its type is closed
    /// over them in one.
    fn type_of_lam(&mut self, e: Id, check: bool) -> Result<Id> {
        let from = self.level(e);
        // A constant function with a closed body needs no fresh
        // variable, opening or closing. Keep nested lambdas on the
        // iterative path so that the stack use does not grow.
        if from == 0
            && let Node::Lam(domain, body) = self.node(e)
            && self.binders(domain) == 0
            && self.binders(body) == 0
            && !matches!(self.node(body), Node::Lam(..))
        {
            if check {
                self.sort_of(domain)?;
            }
            let ty = self.type_of(body, check)?;
            return Ok(self.intern(Node::Pi(domain, ty)));
        }
        let (mut domains, mut variables, mut body) = (vec![], vec![], e);
        while let Node::Lam(domain, inner) = self.node(body) {
            let ty = self.instantiate(domain, &variables)?;
            if check {
                let sort = self.sort_of(ty);
                self.under_failed(sort, &variables)?;
            }
            variables.push(self.local(from + variables.len() as u32, ty, None)?);
            domains.push(domain);
            body = inner;
        }
        let body = self.instantiate(body, &variables)?;
        let ty = self.type_of(body, check);
        let ty = self.under_failed(ty, &variables)?;
        let ty = self.close(ty, &variables, 0)?;
        Ok((domains.into_iter().rev()).fold(ty, |ty, domain| self.intern(Node::Pi(domain, ty))))
    }
    /// The type of nested function types, entered as [`Self::type_of_lam`]
    /// enters functions.
    fn type_of_pi(&mut self, e: Id, check: bool) -> Result<Id> {
        let from = self.level(e);
        let (mut sorts, mut variables, mut body) = (vec![], vec![], e);
        while let Node::Pi(domain, inner) = self.node(body) {
            let ty = self.instantiate(domain, &variables)?;
            let sort = self.sort_at(ty, check);
            sorts.push(self.under_failed(sort, &variables)?);
            variables.push(self.local(from + variables.len() as u32, ty, None)?);
            body = inner;
        }
        let body = self.instantiate(body, &variables)?;
        let sort = self.sort_at(body, check);
        let sort = self.under_failed(sort, &variables)?;
        // a function type into a proposition is one
        let sort = sorts.into_iter().rev().try_fold(sort, |v, u| {
            if v == 0 {
                Ok(0)
            } else {
                self.store.level_max(u, v)
            }
        })?;
        Ok(self.intern(Node::Sort(sort)))
    }
    /// The type of the body of a chain of lets. A let is a definition, not
    /// an arbitrary value with this type: the body is checked with the bound
    /// name standing for its checked value (unfolded where reduction reaches
    /// it), and its type has the values put in, all at once. Not
    /// substituting them into the body keeps a chain of lets linear: each
    /// value is checked once, where it is bound.
    fn type_of_let(&mut self, e: Id, check: bool) -> Result<Id> {
        let from = self.level(e);
        let (mut variables, mut body) = (vec![], e);
        while let Node::Let(ty, value, inner) = self.node(body) {
            let ty = self.instantiate(ty, &variables)?;
            let value = self.instantiate(value, &variables)?;
            if check {
                let checked = self.sort_of(ty).and_then(|_| self.infer(value));
                let vt = self.under_failed(checked, &variables).inspect_err(|why| {
                    // A bad argument belongs to this value unless a nested
                    // let has already located it more precisely.
                    if self.mismatched_let.is_none() && why.ends_with(WRONG_PROOF) {
                        self.mismatched_let = Some((body, variables.len() as u32));
                    }
                })?;
                if !self.equal(vt, ty)? {
                    self.mismatched_let = Some((body, variables.len() as u32));
                    return Err("let value does not have its annotated type".into());
                }
            }
            variables.push(self.local(from + variables.len() as u32, ty, Some(value))?);
            body = inner;
        }
        let body = self.instantiate(body, &variables)?;
        let ty = self.type_of(body, check);
        let ty = self.under_failed(ty, &variables)?;
        self.leave_lets(ty, from)
    }
    /// `result`, worked out with `variables` put in for binders. When it
    /// failed at a `let`, that `let` is noted as it stands under them.
    fn under_failed<T>(&mut self, result: Result<T>, variables: &[Id]) -> Result<T> {
        if result.is_err()
            && let Some((failed, depth)) = self.mismatched_let.take()
        {
            let written = self.close(failed, variables, depth)?;
            self.mismatched_let = Some((written, depth + variables.len() as u32));
        }
        result
    }
    fn sort_of(&mut self, e: Id) -> Result<u32> {
        self.sort_at(e, true)
    }
    /// The universe of the type `e`, checked as [`Self::type_of`] does.
    fn sort_at(&mut self, e: Id, check: bool) -> Result<u32> {
        let ty = self.type_of(e, check)?;
        let ty = self.whnf(ty)?;
        match self.node(ty) {
            Node::Sort(u) => Ok(u),
            _ => Err("expected a logical type".into()),
        }
    }
    fn is_recursor(&self, head: Id) -> bool {
        matches!(self.node(head), Node::Constant(name, _) if name.as_str().ends_with(".rec"))
    }
    /// Whether two calls that reduce no further have equal functions and
    /// equal arguments. They are paired from the last one: what is left of
    /// the longer call is a function to compare with the other's.
    fn equal_calls(&mut self, a: Id, b: Id) -> Result<bool> {
        let ((f, xs), (g, ys)) = (self.spine(a), self.spine(b));
        let paired = xs.len().min(ys.len());
        let (more_x, xs) = xs.split_at(xs.len() - paired);
        let (more_y, ys) = ys.split_at(ys.len() - paired);
        let functions = (self.apps(f, more_x), self.apps(g, more_y));
        let mut pairs: Vec<(Id, Id)> = vec![functions];
        pairs.extend(xs.iter().copied().zip(ys.iter().copied()));
        if self.is_recursor(f) {
            pairs.reverse();
        }
        for (x, y) in pairs {
            if !self.equal(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Two transparent definitions can present the same operation under
    /// different names. Compare the functions on abstract inputs before
    /// forcing applications to large operands.
    fn same_operation(&mut self, f: Id, g: Id) -> Result<bool> {
        if f == g {
            return Ok(true);
        }
        if self.preserve_definitions {
            return Ok(false);
        }
        let (Node::Constant(x, _), Node::Constant(y, _)) = (self.node(f), self.node(g)) else {
            return Ok(false);
        };
        let (Some(left), Some(right)) = (
            self.definitions.get(x.as_str()),
            self.definitions.get(y.as_str()),
        ) else {
            return Ok(false);
        };
        if left.opaque || right.opaque || left.ty != right.ty {
            return Ok(false);
        }
        self.equal(f, g)
    }

    fn head_without_definitions(&mut self, term: Id) -> Result<Id> {
        let old = std::mem::replace(&mut self.preserve_definitions, true);
        let result = self.whnf(term);
        self.preserve_definitions = old;
        result
    }

    /// A projection from a concrete dictionary can select a function
    /// whose body is exactly the other side of a comparison. Check that
    /// single beta step before reducing an open arithmetic expression
    /// (for example, subtraction modulo 2^128). A miss leaves ordinary
    /// conversion in charge. Never open an opaque definition.
    fn projected_body(&mut self, term: Id) -> Result<Option<Id>> {
        let selected = self.head_without_definitions(term)?;
        if selected == term {
            return Ok(None);
        }
        let (head, args) = self.spine(selected);
        let (Node::Constant(name, us), [arg]) = (self.node(head), args.as_slice()) else {
            return Ok(None);
        };
        self.read_in(&name)?;
        let Some(def) = self.definitions.get(name.as_str()) else {
            return Ok(None);
        };
        if def.opaque || def.native {
            return Ok(None);
        }
        let value = def.value;
        let value = if def.params == 0 {
            value
        } else {
            self.at_levels(value, us)?
        };
        let Node::Lam(_, body) = self.node(value) else {
            return Ok(None);
        };
        let arg = self.head_without_definitions(*arg)?;
        self.instantiate(body, &[arg]).map(Some)
    }

    /// What `t` is where it reduces no further whatever its parts are.
    fn form(&self, t: Id) -> Option<Form> {
        let (head, _) = self.spine(t);
        match self.node(head) {
            Node::Pi(..) => Some(Form::Pi),
            Node::Constant(name, _) => {
                let name = name.as_str();
                let given = matches!(name, "Eq" | "Nat.le" | "And" | "Or" | "True" | "False");
                (given || self.inductive_types.contains_key(name)).then_some(Form::Of(head))
            }
            _ => None,
        }
    }
    /// Whether `a` and `b`, which each have a type, are equal.
    /// A caller checks them first: here their types are only read
    /// ([`Self::known_type`]). Reduction keeps a term's type, and the parts
    /// of a term that has one have one too, so the same holds of every pair
    /// that is compared on the way.
    fn equal(&mut self, a: Id, b: Id) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        let key = (a, b, self.preserve_definitions);
        if let Some(&same) = self.compared.get(&key) {
            return Ok(same);
        }
        let same = self.equal_uncached(a, b)?;
        self.compared.insert(key, same);
        Ok(same)
    }
    fn equal_uncached(&mut self, a: Id, b: Id) -> Result<bool> {
        // `t + j` and `u + k`, as numerals of `Nat.succ` over `t` and `u`,
        // are equal exactly when their difference over the smaller offset
        // is: compared so, not one unit at a time.
        let (t, j) = self.offset(a);
        let (u, k) = self.offset(b);
        if j > BigUint::zero() && k > BigUint::zero() {
            let m = (&j).min(&k).clone();
            let a = self.add_numeral(t, j - &m);
            let b = self.add_numeral(u, k - &m);
            return self.equal(a, b);
        }
        // `t - j` and `u - k` over `t` and `u` that are neither numerals
        // nor successors are `j` and `k` units of `Nat.pred` over them,
        // compared the same way.
        let (t, j) = self.pred_offset(a);
        let (u, k) = self.pred_offset(b);
        if j > BigUint::zero()
            && k > BigUint::zero()
            && self.natural_constructor(t)?.is_none()
            && self.natural_constructor(u)?.is_none()
        {
            let m = (&j).min(&k).clone();
            let a = self.sub_numeral(t, j - &m);
            let b = self.sub_numeral(u, k - &m);
            return self.equal(a, b);
        }
        // A name bound by a `let` stands for its value: unfold it alone,
        // before reducing the other side.
        for (x, y) in [(a, b), (b, a)] {
            if let Node::Local(_, _, Some(v)) = self.node(x) {
                return self.equal(v, y);
            }
        }
        // The same constant applied to equal arguments is equal, without
        // unfolding it (Lean's lazy delta reduction tries this first).
        let (fa, xs) = self.spine(a);
        let (fb, ys) = self.spine(b);
        // `x * j` and `y * k` with units to take off `j` and `k`. The
        // equation `x * (t + 1) = x * t + x` leaves `x` against `y` for each
        // unit, and `x` is no numeral that would make the sum compute: the
        // products are equal only when their operands are.
        if fa == fb
            && matches!(self.node(fa), Node::Constant(name, _) if name == "Nat.mul")
            && self.open_multiple(&xs)?
            && self.open_multiple(&ys)?
        {
            return Ok(self.equal(xs[0], ys[0])? && self.equal(xs[1], ys[1])?);
        }
        if !self.preserve_definitions && fa != fb {
            for (head, term, other) in [(fa, a, b), (fb, b, a)] {
                if matches!(self.node(head), Node::Constant(name, _) if name == "PSigma.fst") {
                    let projected = self.head_without_definitions(term)?;
                    if projected != term {
                        return self.equal(projected, other);
                    }
                }
            }
        }
        if !xs.is_empty()
            && xs.len() == ys.len()
            && matches!(self.node(fa), Node::Constant(..))
            && self.same_operation(fa, fb)?
        {
            let mut same = true;
            let pairs = xs.iter().zip(&ys);
            // what a recursor is stuck on first, as below
            let stuck_on = pairs.clone().next_back().filter(|_| self.is_recursor(fa));
            for (x, y) in stuck_on.into_iter().chain(pairs) {
                if !self.equal(*x, *y)? {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok(true);
            }
        }
        if !self.preserve_definitions && fa != fb {
            for (head, term, other) in [(fb, b, a), (fa, a, b)] {
                if self.is_recursor(head) && self.projected_body(term)? == Some(other) {
                    return Ok(true);
                }
            }
        }
        let a = self.whnf(a)?;
        let b = self.whnf(b)?;
        if a == b {
            return Ok(true);
        }
        let na = self.node(a);
        let nb = self.node(b);
        match (&na, &nb) {
            (Node::Sort(u), Node::Sort(v)) => return Ok(u == v),
            (Node::Nat(x), Node::Nat(y)) => return Ok(x == y),
            (Node::Constant(n, us), Node::Constant(m, vs)) if n == m && us == vs => {
                return Ok(true);
            }
            // Two recursors that are stuck differ where what they are stuck
            // on does. Their cases can hold a computation that only a
            // numeral bounds (`n / x` takes `n` steps for an unknown `x`),
            // so they come last.
            (Node::App(..), Node::App(..)) => {
                if self.equal_calls(a, b)? {
                    return Ok(true);
                }
            }
            (Node::Pi(..), Node::Pi(..)) | (Node::Lam(..), Node::Lam(..)) => {
                match self.equal_binders(a, b)? {
                    Some(true) => return Ok(true),
                    // the types of their first variables differ
                    None => return Ok(false),
                    Some(false) => {}
                }
            }
            _ => {}
        }
        // Proof irrelevance only after establishing that both values have the
        // same proposition as their type. Prop itself is not a proposition.
        let at = self.known_type(a)?;
        if self.sort_at(at, false)? == 0 {
            let bt = self.known_type(b)?;
            if self.equal(at, bt)? {
                return Ok(true);
            }
        }
        let at_reduced = self.whnf(at)?;
        if matches!(self.node(at_reduced), Node::Constant(n, _) if n == "PUnit") {
            let bt = self.known_type(b)?;
            return self.equal(at, bt);
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Some(same) = self.structure_eta(x, y)? {
                return Ok(same);
            }
        }
        let (head, _) = self.spine(at_reduced);
        if matches!(self.node(head), Node::Constant(n, _) if self.is_unit(&n)) {
            let bt = self.known_type(b)?;
            return self.equal(at, bt);
        }
        // The eta rule for the fixed dependent-pair record. Check the
        // complete record type before comparing its dependent projections.
        let (a_head, a_fields) = self.spine(a);
        let (b_head, b_fields) = self.spine(b);
        let a_pair = matches!(self.node(a_head),Node::Constant(n,_) if n == "PSigma.mk")
            && a_fields.len() == 4;
        let b_pair = matches!(self.node(b_head),Node::Constant(n,_) if n == "PSigma.mk")
            && b_fields.len() == 4;
        if a_pair {
            let bt = self.known_type(b)?;
            if !self.equal(at, bt)? {
                return Ok(false);
            }
            let Node::Constant(_, levels) = self.node(a_head) else {
                unreachable!()
            };
            let levels = self.levels(levels);
            let fst = self.mk_constant("PSigma.fst", &levels);
            let fst = self.apps(fst, &[a_fields[0], a_fields[1], b]);
            let snd = self.mk_constant("PSigma.snd", &levels);
            let snd = self.apps(snd, &[a_fields[0], a_fields[1], b]);
            return Ok(self.equal(a_fields[2], fst)? && self.equal(a_fields[3], snd)?);
        } else if b_pair {
            return self.equal(b, a);
        }
        // Function eta, at a fresh variable.
        if let Node::Lam(domain, body) = na {
            let bt = self.known_type(b)?;
            let bt = self.whnf(bt)?;
            if let Node::Pi(other, _) = self.node(bt) {
                if !self.equal(domain, other)? {
                    return Ok(false);
                }
                let level = self.level(a).max(self.level(b));
                let variable = self.local(level, domain, None)?;
                let body = self.instantiate(body, &[variable])?;
                let applied = self.app(b, variable);
                return self.equal(body, applied);
            }
        } else if matches!(nb, Node::Lam(..)) {
            return self.equal(b, a);
        }
        Ok(false)
    }
    /// Whether two functions, or two function types, have equal types of
    /// their variables and equal bodies; `None` when the types of the first
    /// variables differ. The binders both have are entered together, up to
    /// where the two are one term.
    fn equal_binders(&mut self, a: Id, b: Id) -> Result<Option<bool>> {
        let from = self.level(a).max(self.level(b));
        let (mut a, mut b, mut variables) = (a, b, vec![]);
        while a != b {
            let (d, e, x, y) = match (self.node(a), self.node(b)) {
                (Node::Pi(d, x), Node::Pi(e, y)) | (Node::Lam(d, x), Node::Lam(e, y)) => {
                    (d, e, x, y)
                }
                _ => break,
            };
            let d = self.instantiate(d, &variables)?;
            let e = self.instantiate(e, &variables)?;
            if !self.equal(d, e)? {
                return Ok((!variables.is_empty()).then_some(false));
            }
            variables.push(self.local(from + variables.len() as u32, d, None)?);
            (a, b) = (x, y);
        }
        let a = self.instantiate(a, &variables)?;
        let b = self.instantiate(b, &variables)?;
        self.equal(a, b).map(Some)
    }
    fn check(&mut self, term: Id, ty: Id) -> Result<()> {
        let sort = self.sort_of(ty)?;
        let inferred = self.infer(term)?;
        if !self.equal(inferred, ty)? {
            return Err(mismatch(sort));
        }
        Ok(())
    }
    /// Admit a definition of a library checked when it was built
    /// (`proverb std build`): its type and value are taken as checked
    /// then, so only read in. A proof's value is not stored: the library
    /// keeps the statement, opaque, so nothing unfolds it.
    /// Whether `name` is free for a new definition.
    fn fresh(&self, name: &str) -> Result<()> {
        if self.definitions.contains_key(name)
            || self.checked_defs.contains_key(name)
            || prelude::arity(name).is_some()
            || self.inductive_of(name).is_some()
        {
            return Err(format!("duplicate logical definition {name}"));
        }
        Ok(())
    }

    fn admit_checked(&mut self, d: Arc<Definition>) -> Result<()> {
        self.fresh(&d.name)?;
        Arc::make_mut(&mut self.checked_defs).insert(d.name.clone(), d);
        Ok(())
    }
    /// Read in the checked definition `name` if it is one and is not read
    /// in yet ([`Kernel::checked_defs`]).
    fn read_in(&mut self, name: &str) -> Result<()> {
        if self.definitions.contains_key(name) {
            return Ok(());
        }
        let Some(d) = self.checked_defs.get(name).cloned() else {
            return Ok(());
        };
        let ty = self.input_shared(&d.r#type, d.level_params)?;
        let value = self.input_shared(&d.value, d.level_params)?;
        let list_operation = !d.opaque_body && prelude::defines_list_operation(&d);
        self.definitions.insert(
            d.name.clone(),
            Admitted {
                source: d.clone(),
                ty,
                value,
                opaque: d.opaque_body,
                params: d.level_params,
                native: false,
                list_operation,
            },
        );
        Ok(())
    }

    #[cfg(test)]
    fn admit(&mut self, d: &Arc<Definition>) -> Result<()> {
        self.admit_located(d, &mut None)
    }
    fn admit_located(
        &mut self,
        d: &Arc<Definition>,
        binding: &mut Option<FailedBinding>,
    ) -> Result<()> {
        self.fresh(&d.name)?;
        let ty = self.input_shared(&d.r#type, d.level_params)?;
        let value = self.input_shared(&d.value, d.level_params)?;
        self.mismatched_let = None;
        if let Err(why) = self.check(value, ty) {
            if let Some((failed, _)) = self.mismatched_let.take() {
                let term = Box::new(self.output(failed));
                let mut body = value;
                while let Node::Lam(_, inner) = self.node(body) {
                    body = inner;
                }
                let mut index = 0;
                while let Node::Let(_, _, inner) = self.node(body) {
                    if body == failed {
                        *binding = Some(FailedBinding::Leading(index, term.clone()));
                        break;
                    }
                    body = inner;
                    index += 1;
                }
                if binding.is_none() {
                    *binding = Some(FailedBinding::Nested(term));
                }
            }
            return Err(why);
        }
        self.publish(d, ty, value);
        Ok(())
    }

    /// Make the checked definition `d`, read in as `ty` and `value`,
    /// visible.
    fn publish(&mut self, d: &Arc<Definition>, ty: Id, value: Id) {
        // The native computation stands for the prelude's definitions only:
        // the body must be theirs, and so must the recursion it names.
        let native = !d.opaque_body
            && prelude::defines_quotient(d)
            && match d.name.as_str() {
                "Nat.mod" => self.definitions.get("Nat.modGo").is_some_and(|g| g.native),
                "Nat.div" => self.definitions.get("Nat.divGo").is_some_and(|g| g.native),
                "Nat.land" | "Nat.lor" | "Nat.xor" => self
                    .definitions
                    .get("Nat.bitwiseGo")
                    .is_some_and(|g| g.native),
                _ => true,
            };
        self.definitions.insert(
            d.name.clone(),
            Admitted {
                source: d.clone(),
                ty,
                value,
                opaque: d.opaque_body,
                params: d.level_params,
                native,
                list_operation: !d.opaque_body && prelude::defines_list_operation(d),
            },
        );
    }

    /// The definition `name` as admitted here, or taken as checked.
    fn source(&self, name: &str) -> Option<&Arc<Definition>> {
        match self.definitions.get(name) {
            Some(admitted) => Some(&admitted.source),
            None => self.checked_defs.get(name),
        }
    }
}

/// An immutable admitted logical environment. Normalization caches may grow,
/// but the declarations and their bodies cannot be replaced after admission.
pub struct CheckedLogicEnv {
    inductives: Arc<LayeredVec<Inductive>>,
    following: Following,
    definitions: Arc<LayeredVec<Arc<Definition>>>,
    reserved: Arc<Vec<String>>,
    kernel: Kernel,
    /// How many of the inductive declarations are known to be admitted, with
    /// all before them.
    complete: usize,
    /// A checked telescope kept between calls ([`Self::set_telescope`]):
    /// a caller that checks many judgements under contexts sharing a
    /// prefix checks each entry of the prefix once.
    telescope: Context,
    record: record::Record,
    /// In a trial ([`Self::start_trial`]), how many definitions and
    /// inductive declarations there were before it.
    before_trial: Option<(usize, usize)>,
}

/// By the name of a definition, the positions of the inductive
/// declarations that follow it ([`Inductive::after`]).
type Following = Arc<HashMap<String, Vec<usize>>>;

/// The positions of some logical types and definitions of a program, each
/// in order.
#[derive(Debug, Default, PartialEq)]
pub(crate) struct LogicRows {
    pub inductives: Vec<usize>,
    pub definitions: Vec<usize>,
}

impl LogicRows {
    /// Those whose names are among some.
    #[cfg(debug_assertions)]
    pub fn named(
        inductives: &LayeredVec<Inductive>,
        definitions: &Definitions,
        among: &dyn Fn(&str) -> bool,
    ) -> Self {
        Self {
            inductives: (0..inductives.len())
                .filter(|&i| among(&inductives[i].name))
                .collect(),
            definitions: (0..definitions.len())
                .filter(|&i| among(definitions.name(i)))
                .collect(),
        }
    }
}

fn following(inductives: &LayeredVec<Inductive>) -> Following {
    let mut following: HashMap<String, Vec<usize>> = HashMap::default();
    for (i, inductive) in inductives.iter().enumerate() {
        if let Some(after) = &inductive.after {
            following.entry(after.clone()).or_default().push(i);
        }
    }
    Arc::new(following)
}

/// The first declaration [`CheckedLogicEnv::revise`] does not admit.
pub(crate) struct NotAdmitted<'a> {
    /// The definition, or `None` for an inductive declaration.
    pub definition: Option<&'a str>,
    pub why: String,
    pub binding: Option<FailedBinding>,
}

impl NotAdmitted<'_> {
    fn inductive(why: String) -> Self {
        NotAdmitted {
            definition: None,
            why,
            binding: None,
        }
    }
}

/// Every declaration of an environment ([`CheckedLogicEnv::declarations`]).
pub struct Declarations<'a> {
    pub inductives: &'a LayeredVec<Inductive>,
    pub definitions: &'a LayeredVec<Arc<Definition>>,
    pub reserved: &'a [String],
}

/// A definition an environment checked, with the exact definitions and
/// inductive declarations it names ([`CheckedLogicEnv::certified`]). Only
/// the kernel makes one, so a copy of that environment on another thread can
/// hand its work back ([`CheckedLogicEnv::admit_certified`]).
pub struct Certified {
    definition: Arc<Definition>,
    uses: Vec<Arc<Definition>>,
    inductives: Vec<Arc<Inductive>>,
    reserved: Arc<Vec<String>>,
}

impl Certified {
    pub fn name(&self) -> &str {
        &self.definition.name
    }
    pub fn definition(&self) -> &Definition {
        &self.definition
    }
}

/// A certificate tied to the exact admitted environment and owned immutable
/// term/type. Returning a successful boolean does not certify later mutations
/// of the caller's original request.
pub struct CheckedTerm {
    inductives: Arc<LayeredVec<Inductive>>,
    definitions: Arc<LayeredVec<Arc<Definition>>>,
    reserved: Arc<Vec<String>>,
    term: Term,
    ty: Term,
}
impl CheckedTerm {
    pub fn type_(&self) -> &Term {
        &self.ty
    }
    pub fn belongs_to(&self, environment: &CheckedLogicEnv) -> bool {
        Arc::ptr_eq(&self.definitions, &environment.definitions)
            && Arc::ptr_eq(&self.inductives, &environment.inductives)
            && Arc::ptr_eq(&self.reserved, &environment.reserved)
    }
    /// Export the same judgement to the reference. Changing this exported
    /// request produces an unchecked request, never a new checked judgement.
    pub fn request(&self) -> Request {
        Request {
            inductives: self.inductives.to_vec(),
            definitions: self.definitions.iter().map(|d| (**d).clone()).collect(),
            level_params: 0,
            reserved: self.reserved.to_vec(),
            term: self.term.clone(),
            r#type: self.ty.clone(),
        }
    }
}
/// A checked judgement whose expected type itself has sort Prop. It still
/// must be matched to the consumer's exact proposition and capture context.
pub struct CheckedProof(CheckedTerm);
impl CheckedProof {
    pub fn belongs_to(&self, environment: &CheckedLogicEnv) -> bool {
        self.0.belongs_to(environment)
    }
    pub fn request(&self) -> Request {
        self.0.request()
    }
}
impl CheckedLogicEnv {
    /// Before working in the store now in place: what the kernel's
    /// tables, caches and the kept telescope hold that it does not share
    /// with the store they were filled under is forgotten
    /// ([`Self::with_store`]).
    fn own(&mut self) {
        // a judgement that failed before may have left a `let` noted, of a
        // store that is gone
        self.kernel.mismatched_let = None;
        if self.kernel.store.catch_up(&mut self.kernel.lineage) {
            return;
        }
        let here = self.kernel.store.lineage();
        if self.kernel.lineage.is_empty() {
            // first called with its own store in place (`with_store` makes
            // sure): what was made so far was made in it
            self.kernel.lineage = here;
        } else {
            let kept = proverb_store::terms::kept(&self.kernel.lineage, &here);
            self.kernel.forget_past(kept);
            self.forget_telescope_past(kept);
            self.kernel.lineage = here;
        }
    }

    /// Runs `f` with the environment working in `st`, a store the caller
    /// keeps; the environment's own store is set aside meanwhile. The
    /// kernel's tables and caches are keyed by id: each call into the
    /// environment first forgets what they hold past what the store it
    /// works in shares with the one they were filled under
    /// (`proverb_store::terms::kept`). Admitted declarations must lie in
    /// what is shared.
    ///
    /// # Panics
    /// When an admitted declaration's terms are not in the store worked in.
    /// The store the environment works in: during [`Self::with_store`],
    /// the caller's.
    pub fn store(&self) -> &Store {
        &self.kernel.store
    }

    pub fn with_store<R>(&mut self, st: &mut Store, f: impl FnOnce(&mut Self) -> R) -> R {
        if self.kernel.lineage.is_empty() {
            // what was made so far was made in the environment's own store
            self.kernel.lineage = self.kernel.store.lineage();
        }
        std::mem::swap(&mut self.kernel.store, st);
        let r = f(self);
        std::mem::swap(&mut self.kernel.store, st);
        r
    }

    /// Drop the kept telescope when a variable of it is not within `kept`.
    fn forget_telescope_past(&mut self, kept: Counts) {
        if self
            .telescope
            .variables
            .iter()
            .any(|v| !v.reach().within(kept))
        {
            self.telescope = Context::default();
        }
    }

    pub fn new(definitions: Vec<Definition>) -> Result<Self> {
        Self::with_inductives(&[], definitions)
    }
    /// An environment of inductive declarations and definitions, admitted in
    /// order: each inductive one before the definitions, or right after the
    /// one it names ([`Inductive::after`]).
    pub fn with_inductives(inductives: &[Inductive], definitions: Vec<Definition>) -> Result<Self> {
        let mut store = Store::new();
        let mut env = Self::with_inductives_in(&mut store, inductives, definitions)?;
        // the environment keeps the store it was admitted in
        env.kernel.store = store;
        Ok(env)
    }
    /// An environment admitted in `st`, a store the caller keeps: the
    /// environment is then used in `st` or a store over it
    /// ([`Self::with_store`]).
    pub fn with_inductives_in<'a>(
        st: &mut Store,
        inductives: impl IntoIterator<Item = &'a Inductive>,
        definitions: Vec<Definition>,
    ) -> Result<Self> {
        Self::admitted_in(st, inductives, definitions, false)
    }
    /// The environment of the inductive types of a stored library, which
    /// were checked when it was built: they are declared without checking
    /// their universes again, and so are those [`Self::admit_following`]
    /// admits, until [`Self::end_stored`]. Only for a library image.
    pub(crate) fn with_stored_inductives_in<'a>(
        st: &mut Store,
        inductives: impl IntoIterator<Item = &'a Inductive>,
    ) -> Result<Self> {
        Self::admitted_in(st, inductives, vec![], true)
    }
    /// The stored library is loaded: what is admitted next is checked.
    pub(crate) fn end_stored(&mut self) {
        self.kernel.stored_types = false;
    }
    fn admitted_in<'a>(
        st: &mut Store,
        inductives: impl IntoIterator<Item = &'a Inductive>,
        definitions: Vec<Definition>,
        stored: bool,
    ) -> Result<Self> {
        let inductives: LayeredVec<Inductive> = inductives.into_iter().cloned().collect();
        let mut env = Self {
            following: following(&inductives),
            inductives: Arc::new(inductives),
            definitions: Arc::default(),
            reserved: Arc::default(),
            kernel: Kernel::default(),
            complete: 0,
            telescope: Context::default(),
            record: record::Record::default(),
            before_trial: None,
        };
        env.kernel.lineage = st.lineage();
        env.kernel.stored_types = stored;
        env.with_store(st, |env| {
            let first = env.inductives.iter().filter(|i| i.after.is_none());
            env.kernel.admit_inductives(first)?;
            definitions.into_iter().try_for_each(|d| env.admit(d))
        })?;
        Ok(env)
    }
    /// The body of the admitted definition `name`, for elaboration to read:
    /// it decides nothing. `read` is told each definition it is read from.
    pub fn body_of(&mut self, name: &str, read: &mut dyn FnMut(&str)) -> Option<Term> {
        unfold::body(name, &mut |name| {
            read(name);
            self.kernel.read_in(name).ok()?;
            let value = self.kernel.definitions.get(name)?.value;
            Some(self.kernel.output(value))
        })
    }
    /// Reserve the admitted inductive types `names` to the prelude: their
    /// constructors and recursor may not be named in what is checked or
    /// admitted from now on (`core.check.bound`).
    pub fn reserve<'a>(&mut self, names: impl IntoIterator<Item = &'a String>) {
        for name in names {
            Arc::make_mut(&mut self.reserved).push(name.clone());
            if Arc::make_mut(&mut self.kernel.reserved).insert(name.clone()) {
                self.kernel.read_back.clear();
                self.kernel.read_names.clear();
            }
        }
    }

    /// A copy of this environment to extend on its own: its declarations
    /// and tables, with no store and no results of its own. An environment
    /// admitted once (a library's) is forked by each use, which admits its
    /// own declarations after it; nothing a fork admits reaches another.
    /// The environment must not be in [`Self::with_store`]. After
    /// [`Self::share`] this copies little.
    pub fn fork(&self) -> Self {
        self.fork_prefix(self.definitions.len())
    }

    /// Put the tables where all forks made from now on read them, but for the
    /// few entries that were added since the last time.
    pub fn share(&mut self) {
        self.share_tables(Share::Many);
    }

    /// The same for all entries: a session forks this for each edit.
    pub(crate) fn settle(&mut self) {
        self.share_tables(Share::All);
    }

    fn share_tables(&mut self, which: Share) {
        let k = &mut self.kernel;
        k.names.share(which);
        k.numerals.share(which);
        k.needs.share(which);
        k.definitions.share(which);
        k.inductives.share(which);
        k.inductive_types.share(which);
        k.ctor_of.share(which);
        k.primitive_types.share(which);
    }

    fn copy_admitted(&self, kernel: &mut Kernel, d: &Definition) {
        if let Some(library) = self.kernel.checked_defs.get(&d.name) {
            Arc::make_mut(&mut kernel.checked_defs).insert(d.name.clone(), library.clone());
        } else {
            let admitted = self.kernel.definitions[&d.name].clone();
            kernel.definitions.insert(d.name.clone(), admitted);
        }
    }

    /// Whether this environment was made in `st` or a store it extends,
    /// after exactly these inductive types and reserved names. A checker
    /// can then start from its definitions ([`Self::revise`]).
    pub fn declared_after<'a>(
        &self,
        st: &Store,
        inductives: impl Iterator<Item = &'a Inductive>,
        reserved: impl Iterator<Item = &'a String>,
    ) -> bool {
        let made_in = self.kernel.lineage.iter().map(|l| l.serial);
        let here = st.lineage();
        here.iter()
            .map(|l| l.serial)
            .take(self.kernel.lineage.len())
            .eq(made_in)
            && self.inductives.iter().eq(inductives)
            && self.reserved.iter().eq(reserved)
    }

    /// Whether the declarations here have these names, in this order.
    pub(crate) fn declares_in_order(
        &self,
        inductives: &LayeredVec<Inductive>,
        definitions: &Definitions,
    ) -> bool {
        let types = self.inductives.iter().map(|i| &i.name);
        let terms = self.definitions.iter().map(|d| d.name.as_str());
        types.eq(inductives.iter().map(|i| &i.name)) && terms.eq(definitions.names())
    }

    /// How many leading definitions include every one that was taken as
    /// checked ([`Self::admit_checked`]), not checked here.
    pub(crate) fn assumed(&self) -> usize {
        let checked = |&i: &usize| {
            self.kernel
                .checked_defs
                .contains_key(&self.definitions[i].name)
        };
        let last = (0..self.definitions.len()).rev().find(checked);
        last.map_or(0, |last| last + 1)
    }

    /// Recheck the suffix in declaration order. The caller has established
    /// the exact prefix and store lineage. Through opaque value edits the
    /// visible prefix remains equal, so an unchanged row keeps its checked
    /// terms. Never expose a later declaration while checking an edit.
    pub(crate) fn revise<'a>(
        &self,
        st: &mut Store,
        mut prefix: usize,
        suffix: impl Iterator<Item = &'a Definition>,
    ) -> std::result::Result<(Self, AdmissionReuse), NotAdmitted<'a>> {
        let mut suffix = suffix.peekable();
        while let Some(old) = self.definitions.get(prefix) {
            if suffix.next_if(|d| *d == old.as_ref()).is_none() {
                break;
            }
            prefix += 1;
        }
        let mut next = self.fork_prefix(prefix);
        if suffix.peek().is_none() {
            next.all_inductives_admitted()
                .map_err(NotAdmitted::inductive)?;
            let exact = prefix == self.definitions.len();
            return Ok((
                next,
                AdmissionReuse {
                    count: prefix,
                    exact,
                    same_interface: exact,
                    edited: vec![],
                },
            ));
        }
        let mut reused = prefix;
        let mut same = true;
        let mut edited = vec![];
        next.with_store(st, |env| {
            for d in suffix {
                if same {
                    let prior = self.definitions.get(env.definitions.len());
                    if let Some(old) = prior.filter(|old| old.as_ref() == d) {
                        self.copy_admitted(&mut env.kernel, old);
                        Arc::make_mut(&mut env.definitions).push(old.clone());
                        env.admit_following().map_err(NotAdmitted::inductive)?;
                        reused += 1;
                        continue;
                    }
                    same = prior.is_some_and(|old| old.same_interface(d));
                    if same {
                        edited.push(d.name.clone());
                    }
                }
                let mut binding = None;
                env.admit_located(d.clone(), &mut binding)
                    .map_err(|why| NotAdmitted {
                        definition: Some(&d.name),
                        why,
                        binding,
                    })?;
                env.admit_following().map_err(NotAdmitted::inductive)?;
            }
            Ok(())
        })?;
        next.all_inductives_admitted()
            .map_err(NotAdmitted::inductive)?;
        let same_interface = same && next.definitions.len() == self.definitions.len();
        Ok((
            next,
            AdmissionReuse {
                count: reused,
                exact: false,
                same_interface,
                edited,
            },
        ))
    }

    /// This environment with the logical types and definitions of another
    /// revision of its program. The rows `now` are checked, in the order they
    /// are declared, and take the place of those at `last` in this one. The
    /// others stand: the caller has found that they name none of the former,
    /// directly or through others, and that every row that differs is among
    /// them. That each row stands after those that it uses is the caller's too:
    /// one that only moved was admitted before, and its place is not looked
    /// at. Such rows, by where they are in the new revision, are `moved`.
    /// Nothing that was worked out before is kept, for it can be about them.
    /// None when one is not admitted: only a check in full order can say why.
    pub(crate) fn exchange(
        &self,
        st: &mut Store,
        inductives: &LayeredVec<Inductive>,
        definitions: &Definitions,
        last: &LogicRows,
        now: &LogicRows,
        moved: &LogicRows,
    ) -> Option<Self> {
        let mut kernel = self.inductive_kernel();
        kernel.reserved = self.kernel.reserved.clone();
        kernel.definitions = self.kernel.definitions.clone();
        kernel.checked_defs = self.kernel.checked_defs.clone();
        for &i in &last.inductives {
            kernel.withdraw_inductive(&self.inductives[i]);
        }
        for &i in &last.definitions {
            kernel.definitions.remove(&self.definitions[i].name)?;
        }
        let after = |rows: &LayeredVec<Inductive>, i: usize| rows.get(i)?.after.clone();
        let follows = |i: &usize| after(&self.inductives, *i) == after(inductives, *i);
        let same_order = moved.inductives.is_empty()
            && last.inductives.iter().chain(&now.inductives).all(follows);
        let same_definitions = [last, now, moved].iter().all(|r| r.definitions.is_empty());
        let mut next = Self {
            inductives: Arc::new(inductives.clone()),
            following: if same_order {
                self.following.clone()
            } else {
                following(inductives)
            },
            definitions: match same_definitions {
                true => self.definitions.clone(),
                false => Arc::new(definitions.0.clone()),
            },
            reserved: self.reserved.clone(),
            kernel,
            complete: 0,
            telescope: Context::default(),
            before_trial: None,
            record: self.record.clone(),
        };
        debug_assert_eq!(next.following, following(inductives));
        // An inductive declaration comes before every definition, or right
        // after the one that it follows.
        let mut order = std::collections::BTreeSet::new();
        for &i in &now.inductives {
            let place = match &inductives[i].after {
                Some(name) => Some(definitions.position(name)?),
                None => None,
            };
            order.insert((place, Some(i)));
        }
        order.extend(now.definitions.iter().map(|&i| (Some(i), None)));
        next.with_store(st, |env| {
            env.own();
            for (place, inductive) in order {
                match (inductive, place) {
                    // with the first of a group, all of it
                    (Some(i), _) => {
                        let group = &inductives[i].group;
                        if group
                            .first()
                            .is_none_or(|first| *first == inductives[i].name)
                        {
                            let types = inductives.iter().skip(i).take(group.len().max(1));
                            env.kernel.admit_inductives(types).ok()?;
                        }
                    }
                    (None, Some(i)) => {
                        env.kernel
                            .admit_located(&definitions.0[i], &mut None)
                            .ok()?;
                    }
                    (None, None) => unreachable!("a definition has a place"),
                }
            }
            Some(())
        })?;
        // Every other one stands, and was admitted.
        #[cfg(debug_assertions)]
        assert!(next.all_inductives_admitted().is_ok());
        next.complete = next.inductives.len();
        Some(next)
    }

    /// Restore the environment just after an ordered prefix. Only syntax
    /// tables are independent of the discarded declarations. In particular
    /// even an unchanged term may now have a different type or normal form.
    /// The caller must use the same store or a descendant, as for fork.
    fn fork_prefix(&self, count: usize) -> Self {
        let k = &self.kernel;
        let mut kernel = self.inductive_kernel();
        kernel.reserved = k.reserved.clone();
        let definitions = if count == self.definitions.len() {
            kernel.definitions = k.definitions.clone();
            kernel.checked_defs = k.checked_defs.clone();
            kernel.primitive_types = k.primitive_types.clone();
            self.definitions.clone()
        } else {
            let mut prefix = (*self.definitions).clone();
            while prefix.len() > count {
                prefix.swap_remove(prefix.len() - 1);
            }
            for d in prefix.iter() {
                self.copy_admitted(&mut kernel, d);
            }
            // those that follow a definition past the prefix are admitted
            // again after it
            for (after, rows) in self.following.iter() {
                if !kernel.definitions.contains_key(after)
                    && !kernel.checked_defs.contains_key(after)
                {
                    for &i in rows {
                        kernel.withdraw_inductive(&self.inductives[i]);
                    }
                }
            }
            Arc::new(prefix)
        };
        Self {
            inductives: self.inductives.clone(),
            following: self.following.clone(),
            definitions,
            reserved: self.reserved.clone(),
            kernel,
            complete: if count == self.definitions.len() {
                self.complete
            } else {
                0
            },
            telescope: Context::default(),
            record: self.record.clone(),
            before_trial: None,
        }
    }
    /// Admit one more inductive type (RFC 0031) after what is admitted. Its
    /// `after` says which admitted definition is the last that it rests on. An
    /// error leaves the environment not to be used again.
    pub fn admit_inductive(&mut self, inductive: Inductive) -> Result<()> {
        self.admit_group(vec![inductive])
    }
    /// [`Self::admit_inductive`] for types declared together (RFC 0127).
    pub fn admit_group(&mut self, types: Vec<Inductive>) -> Result<()> {
        self.own();
        for i in &types {
            let follows = match &i.after {
                Some(d) => self.kernel.is_definition(d),
                None => !self.kernel.rests_on_definition(i),
            };
            if !follows {
                return Err(format!(
                    "{} does not say which definition it follows",
                    i.name
                ));
            }
        }
        self.kernel.admit_inductives(&types)?;
        for i in types {
            if let Some(after) = &i.after {
                let after = Arc::make_mut(&mut self.following).entry(after.clone());
                after.or_default().push(self.inductives.len());
            }
            Arc::make_mut(&mut self.inductives).push(i);
        }
        Ok(())
    }
    /// Declare `more` inductive types after those declared, as if all had
    /// been declared together before the definitions admitted so far: those
    /// that follow one of these, or none, are admitted now, the others after
    /// theirs ([`Self::admit_following`]). One that names a declaration that
    /// comes after its own place in that order is refused. An error leaves
    /// the environment not to be used again.
    pub(crate) fn declare(&mut self, more: impl IntoIterator<Item = Inductive>) -> Result<()> {
        self.own();
        let declared = self.inductives.len();
        let inductives = Arc::make_mut(&mut self.inductives);
        inductives.extend(more);
        let places = inductive::Places::new(&self.definitions, inductives.iter().take(declared));
        let mut now: Vec<_> = (inductives.iter().skip(declared))
            .filter_map(|i| Some((places.after(i)?, i)))
            .collect();
        now.sort_by_key(|(place, _)| *place);
        for &(place, i) in &now {
            if let Some(n) = self.kernel.named_past(&places, place, i) {
                return Err(format!("{} names {n}, which comes after it", i.name));
            }
        }
        (self.kernel).admit_inductives(now.into_iter().map(|(_, i)| i))?;
        self.following = following(inductives);
        Ok(())
    }
    /// Admit the inductive declarations that follow the definition admitted
    /// last. [`Self::admit`] does both; a caller that says which of them
    /// failed takes the two steps itself.
    pub(crate) fn admit_following(&mut self) -> Result<()> {
        self.own();
        let last = self.definitions.last();
        let after = last.and_then(|d| self.following.get(&d.name));
        let types = after.into_iter().flatten();
        (self.kernel).admit_inductives(types.map(|&i| &self.inductives[i]))
    }
    /// Whether every inductive declaration has been admitted: one that names
    /// a definition no one declares never is.
    pub fn all_inductives_admitted(&mut self) -> Result<()> {
        let admitted = |i: &Inductive| self.kernel.inductive_types.contains_key(&i.name);
        let mut unknown = (self.complete..self.inductives.len()).map(|i| &self.inductives[i]);
        match unknown.find(|i| !admitted(i)) {
            None => {
                self.complete = self.inductives.len();
                Ok(())
            }
            Some(i) => Err(format!(
                "{} follows no definition {}",
                i.name,
                i.after.as_deref().unwrap_or_default()
            )),
        }
    }
    /// Start a trial: [`Self::end_trial`] makes this environment what it is
    /// now, so what is admitted meanwhile is known only until then.
    pub(crate) fn start_trial(&mut self) {
        self.kernel.mark();
        self.before_trial = Some((self.definitions.len(), self.inductives.len()));
    }

    /// End the trial [`Self::start_trial`] started: nothing admitted in it
    /// is left, nor any answer the kernel found in it.
    pub(crate) fn end_trial(&mut self) {
        let Some((definitions, inductives)) = self.before_trial.take() else {
            return;
        };
        self.telescope = Context::default();
        self.kernel.back();
        for tried in self.definitions.iter().skip(definitions) {
            for &i in self.following.get(&tried.name).into_iter().flatten() {
                self.kernel.withdraw_inductive(&self.inductives[i]);
            }
        }
        for tried in self.inductives.iter().skip(inductives) {
            self.kernel.withdraw_inductive(tried);
        }
        self.complete = self.complete.min(inductives);
        if self.inductives.len() > inductives {
            Arc::make_mut(&mut self.inductives).truncate(inductives);
            self.following = following(&self.inductives);
        }
        if self.definitions.len() > definitions {
            Arc::make_mut(&mut self.definitions).truncate(definitions);
        }
    }
    /// Consume this environment and admit one more definition without
    /// rechecking the unchanged prefix. Existing certificates keep their
    /// original immutable snapshot and do not belong to the extended one.
    pub fn with_definition(mut self, definition: Definition) -> Result<Self> {
        self.admit(definition)?;
        Ok(self)
    }
    /// Admit one more definition in place, and the inductive declarations
    /// that follow it; a definition not admitted leaves the environment as
    /// it was.
    pub fn admit(&mut self, definition: Definition) -> Result<()> {
        self.admit_located(definition, &mut None)?;
        self.admit_following()
    }
    /// Admit one more definition, without what follows it
    /// ([`Self::admit_following`]).
    pub(crate) fn admit_located(
        &mut self,
        definition: Definition,
        binding: &mut Option<FailedBinding>,
    ) -> Result<()> {
        self.own();
        let definition = Arc::new(definition);
        self.kernel.admit_located(&definition, binding)?;
        Arc::make_mut(&mut self.definitions).push(definition);
        Ok(())
    }

    /// Evidence that this environment checked its definition `name`;
    /// `None` when it has none, or took it as checked.
    pub fn certified(&self, name: &str) -> Option<Certified> {
        if self.kernel.checked_defs.contains_key(name) {
            return None;
        }
        let definition = self.kernel.definitions.get(name)?.source.clone();
        let (mut uses, mut inductives) = (vec![], vec![]);
        let mut names = definition.r#type.constants();
        names.extend(definition.value.constants());
        for used in names {
            if let Some(d) = self.kernel.source(used) {
                uses.push(d.clone());
            } else if let Some(i) = self.kernel.inductive_of(used) {
                inductives.push(self.kernel.inductives[i].source.clone());
            }
        }
        Some(Certified {
            uses,
            definition,
            inductives,
            reserved: self.reserved.clone(),
        })
    }

    /// Admit a definition another environment checked, without checking it
    /// again.
    ///
    /// A judgement about a term depends only on the inductive declarations
    /// and the definitions the term reaches. This accepts the definition only
    /// when every one it names is here, and is the very one it was checked
    /// with. What those name in turn was fixed when each was admitted, so all
    /// it reaches is the same. What follows this definition is not admitted
    /// yet ([`Self::admit_following`]).
    pub fn admit_certified(&mut self, certified: &Certified) -> Result<()> {
        self.own();
        let same = |used: &Arc<Definition>| {
            self.kernel
                .source(&used.name)
                .is_some_and(|here| Arc::ptr_eq(here, used))
        };
        let same_type = |used: &Arc<Inductive>| {
            let here = self.kernel.inductives.get(&used.name);
            here.is_some_and(|here| Arc::ptr_eq(&here.source, used))
        };
        if !Arc::ptr_eq(&self.reserved, &certified.reserved)
            || !certified.uses.iter().all(same)
            || !certified.inductives.iter().all(same_type)
        {
            return Err("it was checked in another environment".into());
        }
        self.replay(&certified.definition)
    }

    /// Publish a definition after the caller has verified the identity
    /// of its checked dependencies. Read both terms in this store and
    /// preserve all checks on names, levels and reserved constructors.
    pub(crate) fn replay(&mut self, d: &Arc<Definition>) -> Result<()> {
        self.own();
        self.kernel.fresh(&d.name)?;
        let ty = self.kernel.input_shared(&d.r#type, d.level_params)?;
        let value = self.kernel.input_shared(&d.value, d.level_params)?;
        self.kernel.publish(d, ty, value);
        Arc::make_mut(&mut self.definitions).push(d.clone());
        Ok(())
    }
    /// Admit a definition of a library checked when it was built, without
    /// checking it again: trusted, as the library's build checked it. What
    /// follows it is not admitted yet ([`Self::admit_following`]).
    pub fn admit_checked(&mut self, definition: Definition) -> Result<()> {
        self.admit_checked_shared(Arc::new(definition))
    }

    fn inductive_kernel(&self) -> Kernel {
        let k = &self.kernel;
        Kernel {
            names: k.names.clone(),
            numerals: k.numerals.clone(),
            lists: k.lists,
            needs: k.needs.clone(),
            inductives: k.inductives.clone(),
            inductive_types: k.inductive_types.clone(),
            ctor_of: k.ctor_of.clone(),
            preserve_definitions: k.preserve_definitions,
            unfold_native: k.unfold_native,
            lineage: k.lineage.clone(),
            ..Kernel::default()
        }
    }

    pub(crate) fn admit_checked_shared(&mut self, definition: Arc<Definition>) -> Result<()> {
        self.own();
        self.kernel.admit_checked(definition.clone())?;
        Arc::make_mut(&mut self.definitions).push(definition);
        Ok(())
    }
    /// What is admitted here, for the comparison with Lean's kernel: the
    /// inductive declarations and the definitions, each in order and with its
    /// proof, and the reserved names.
    pub fn declarations(&self) -> Declarations<'_> {
        Declarations {
            inductives: &self.inductives,
            definitions: &self.definitions,
            reserved: &self.reserved,
        }
    }
    /// Whether the definition `d` of this environment is a proof, its type a
    /// proposition: it is never unfolded.
    pub fn is_proof(&mut self, d: &Definition) -> Result<bool> {
        self.own();
        let ty = match self.kernel.definitions.get(&d.name) {
            Some(admitted) => admitted.ty,
            None => self.kernel.input_shared(&d.r#type, d.level_params)?,
        };
        let sort = self.kernel.infer(ty)?;
        let sort = self.kernel.whnf(sort)?;
        Ok(matches!(self.kernel.node(sort), Node::Sort(0)))
    }
    /// Infer a closed term's type while checking every subterm. Elaborators
    /// may use this to construct candidates.
    pub fn infer(&mut self, term: Term) -> Result<CheckedTerm> {
        self.own();
        let input = self.kernel.input(&term)?;
        self.kernel.check_scope(input, 0)?;
        let ty = self.kernel.infer(input)?;
        Ok(CheckedTerm {
            inductives: self.inductives.clone(),
            definitions: self.definitions.clone(),
            reserved: self.reserved.clone(),
            term,
            ty: self.kernel.output(ty),
        })
    }
    /// The level parameters that the inductive type `name` has, which its
    /// constructors and its recursor take too.
    pub fn level_params_of(&self, name: &str) -> u32 {
        self.kernel.inductive_params(name) as u32
    }
    /// The type of the recursor `rec` into `Sort u`, over the level
    /// parameters of the type it is of and one more, which `u` may name.
    pub fn recursor_type(&mut self, rec: &str, u: Level) -> Result<Term> {
        self.own();
        let own = match self.kernel.recursor_of(rec) {
            Some((t, _)) => self.level_params_of(t),
            None => return Err(format!("`{rec}` is no recursor")),
        };
        let levels = (0..own).map(Level::param).chain([u]).collect();
        let name = rec.to_string();
        let input = self.kernel.input(&Term::Constant { name, levels })?;
        self.kernel.check_scope(input, own + 1)?;
        let ty = self.kernel.infer(input)?;
        Ok(self.kernel.output(ty))
    }
    /// Compute a checked value for source comparison, preserving all named
    /// declarations, including compact sealed projection aliases. Beta, let and
    /// primitive reduction use the existing rules. This is a candidate-building
    /// convenience, not a change to kernel conversion or a proof certificate.
    pub fn normalize_opaque(&mut self, term: Term) -> Result<Term> {
        self.own();
        self.normalize_opaque_in_context([], &term)
    }

    /// Preserve the caller's binders without normalizing or exporting their
    /// types again as part of the returned candidate.
    pub fn normalize_opaque_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        term: &Term,
    ) -> Result<Term> {
        self.own();
        fn go(k: &mut Kernel, term: Id) -> Result<Id> {
            let term = k.whnf(term)?;
            let node = k.node(term);
            let result = match node {
                Node::App(f, args) => {
                    let f = go(k, f)?;
                    // The last field of PSigma.mk.{u,0} is a checked proof.
                    // Forcing it here would expand, for example, a compact
                    // induction up to a 128-bit maximum into one step per Nat.
                    // Projection and ordinary kernel conversion still reduce
                    // proofs when an enclosing eliminator actually needs one.
                    let has_proof = matches!(k.node(f),
                        Node::Constant(name, levels) if name == "PSigma.mk" && k.levels(levels).get(1) == Some(&0));
                    let mut args = k.store.args(args);
                    for (i, a) in args.iter_mut().enumerate() {
                        if !(has_proof && i == 3) {
                            *a = go(k, *a)?;
                        }
                    }
                    k.apps(f, &args)
                }
                Node::Lam(domain, body) | Node::Pi(domain, body) => {
                    let lambda = matches!(node, Node::Lam(..));
                    let domain = go(k, domain)?;
                    let variable = k.local(k.level(term), domain, None)?;
                    let body = k.instantiate(body, &[variable])?;
                    let body = go(k, body)?;
                    let body = k.close(body, &[variable], 0)?;
                    k.intern(if lambda {
                        Node::Lam(domain, body)
                    } else {
                        Node::Pi(domain, body)
                    })
                }
                _ => term,
            };
            Ok(result)
        }
        let context = self.checked_context(domains)?;
        let term = self.kernel.input_under(&context, term)?;
        self.kernel.infer(term)?;
        let old = std::mem::replace(&mut self.kernel.preserve_definitions, true);
        let result = go(&mut self.kernel, term);
        self.kernel.preserve_definitions = old;
        self.kernel.output_under(&context, result?)
    }
    /// The type of an open term under a checked telescope, as the kernel
    /// infers it (unreduced). A proof-building convenience: the candidate
    /// built from it is checked again when admitted.
    pub fn infer_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        term: &Term,
    ) -> Result<Term> {
        self.own();
        let context = self.checked_context(domains)?;
        let term = self.kernel.input_under(&context, term)?;
        let ty = self.kernel.infer(term)?;
        self.kernel.output_under(&context, ty)
    }

    /// The weak head normal form of an open term under a checked telescope.
    pub fn whnf_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        term: &Term,
    ) -> Result<Term> {
        self.own();
        let context = self.checked_context(domains)?;
        let term = self.kernel.input_under(&context, term)?;
        self.kernel.infer(term)?;
        let term = self.kernel.whnf(term)?;
        self.kernel.output_under(&context, term)
    }

    /// The weak head normal form of an open term under a checked telescope
    /// that unfolds no named definition: beta, let, iota and primitive
    /// steps only. A proof-search convenience, not a certificate.
    pub fn whnf_opaque_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        term: &Term,
    ) -> Result<Term> {
        self.own();
        let context = self.checked_context(domains)?;
        whnf_opaque(&mut self.kernel, &context, term)
    }

    /// The universe level of an open type under a checked telescope.
    pub fn sort_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        ty: &Term,
    ) -> Result<u32> {
        self.own();
        let context = self.checked_context(domains)?;
        let ty = self.kernel.input_under(&context, ty)?;
        self.kernel.sort_of(ty)
    }

    /// Expose the head of a checked type, including beneath its Pi telescope.
    /// This is a proof-search convenience, not a certificate: consumers must
    /// still check the candidate against the original obligation.
    pub fn reduce_type(&mut self, ty: Term) -> Result<Term> {
        self.own();
        fn go(k: &mut Kernel, term: Id) -> Result<Id> {
            let term = k.whnf(term)?;
            if let Node::Pi(domain, body) = k.node(term) {
                let variable = k.local(k.level(term), domain, None)?;
                let body = k.instantiate(body, &[variable])?;
                let body = go(k, body)?;
                let body = k.close(body, &[variable], 0)?;
                Ok(k.intern(Node::Pi(domain, body)))
            } else {
                Ok(term)
            }
        }
        let ty = self.kernel.input(&ty)?;
        self.kernel.check_scope(ty, 0)?;
        self.kernel.sort_of(ty)?;
        let reduced = go(&mut self.kernel, ty)?;
        Ok(self.kernel.output(reduced))
    }
    /// Check an open judgement under a fully validated dependent telescope.
    /// This is the same judgement as closing the term with lambdas and its
    /// type with Pis, without constructing and interning those wrapper trees.
    /// Every domain is checked, including unused domains. This returns no
    /// reusable certificate; final source/core certificates still check closed.
    pub fn check_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        term: &Term,
        ty: &Term,
    ) -> Result<()> {
        self.own();
        self.check_terms_in_context(domains, [(term, ty)])
    }

    /// Check several open judgements under the same dependent telescope.
    pub(crate) fn check_terms_in_context<'a, 't>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        judgements: impl IntoIterator<Item = (&'t Term, &'t Term)>,
    ) -> Result<()> {
        let context = self.checked_context(domains)?;
        check_judgements(&mut self.kernel, &context, judgements)
    }

    /// The first of `candidates` definitionally equal to `target`, all
    /// open under one telescope, which is checked once. A candidate that
    /// does not type check is passed over. A proof-search convenience:
    /// the proof built from it is checked again.
    pub fn first_equal_in_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
        target: &Term,
        candidates: &[Term],
    ) -> Result<Option<usize>> {
        self.own();
        let context = self.checked_context(domains)?;
        first_equal(&mut self.kernel, &context, target, candidates)
    }

    fn checked_context<'a>(
        &mut self,
        domains: impl IntoIterator<Item = &'a Term>,
    ) -> Result<Context> {
        self.checked_entries(domains.into_iter().map(|d| (d, None)))
    }

    /// A telescope of variables, each with its type and, for one bound
    /// by a `let`, its value: each type is checked to be a type, and each
    /// value to have its type, under the entries before it.
    fn checked_entries<'a>(
        &mut self,
        entries: impl IntoIterator<Item = (&'a Term, Option<&'a Term>)>,
    ) -> Result<Context> {
        let mut context = Context::default();
        for (domain, value) in entries {
            check_entry(&mut self.kernel, &mut context, domain, value)?;
        }
        Ok(context)
    }

    /// The number of entries of the kept telescope.
    pub fn telescope_len(&self) -> usize {
        self.telescope.variables.len()
    }

    /// Keep the first `keep` entries of the kept telescope and extend it
    /// by `more`, each checked as [`Self::check_under`] checks its
    /// entries. When one does not check, the telescope keeps those before
    /// it and the error is returned.
    pub fn set_telescope(&mut self, keep: usize, more: &[(Term, Option<Term>)]) -> Result<()> {
        self.extend_telescope(keep, more, Kernel::input_under)
    }

    /// As [`Self::set_telescope`], reading the proposed entries in the
    /// current store and checking them in order under the retained prefix.
    pub(crate) fn set_stored_telescope(
        &mut self,
        keep: usize,
        more: &[(Id, Option<Id>)],
    ) -> Result<()> {
        self.extend_telescope(keep, more, |k, context, id| k.take(context, *id))
    }

    /// Restore the common prefix before setting its level context.
    /// Switching stores can discard a telescope, including its arity.
    pub(crate) fn keep_telescope(&mut self, keep: usize, arity: u32) -> Result<()> {
        self.set_telescope(keep, &[])?;
        self.telescope.level_params = arity;
        Ok(())
    }

    fn extend_telescope<T>(
        &mut self,
        keep: usize,
        more: &[(T, Option<T>)],
        input: impl Fn(&mut Kernel, &Context, &T) -> Result<Id>,
    ) -> Result<()> {
        self.own();
        if keep > self.telescope.variables.len() {
            return Err("a telescope kept longer than it is".into());
        }
        self.telescope.truncate(keep);
        let mut context = std::mem::take(&mut self.telescope);
        let result = more.iter().try_for_each(|(d, v)| {
            check_entry_with(&mut self.kernel, &mut context, d, v.as_ref(), &input)
        });
        self.telescope = context;
        result
    }

    /// Run `f` under the kept telescope extended by `extra` entries. The
    /// telescope is as it was afterwards, whatever `f` bound.
    fn in_telescope<T>(
        &mut self,
        extra: &[(Term, Option<Term>)],
        f: impl FnOnce(&mut Kernel, &Context) -> Result<T>,
    ) -> Result<T> {
        let mut context = std::mem::take(&mut self.telescope);
        let keep = context.variables.len();
        let kernel = &mut self.kernel;
        let result = extra
            .iter()
            .try_for_each(|(d, v)| check_entry(kernel, &mut context, d, v.as_ref()))
            .and_then(|()| f(kernel, &context));
        context.truncate(keep);
        self.telescope = context;
        result
    }

    /// [`Self::check_under`] under the kept telescope and `extra`.
    pub fn check_here(
        &mut self,
        extra: &[(Term, Option<Term>)],
        term: &Term,
        ty: &Term,
    ) -> Result<()> {
        self.own();
        let record = self.record.clone();
        self.in_telescope(extra, |k, c| {
            check_judgements(k, c, [(term, ty)])?;
            let (term, ty) = (k.input_under(c, term)?, k.input_under(c, ty)?);
            record.typed(k, c, term, ty)
        })
    }

    /// The type of `term` under the kept telescope, and the universe that
    /// type is in: `term : A : Sort u`.
    pub fn infer_sort_id_here(&mut self, term: Id) -> Result<(Id, u32)> {
        self.here([term])?;
        let a = self.kernel.infer(term)?;
        let u = self.kernel.sort_of(a)?;
        self.record
            .typed(&mut self.kernel, &self.telescope, term, a)?;
        Ok((a, u))
    }

    /// [`Self::infer_sort_id_here`] of a `term` that is known to have a type:
    /// it is read without checking `term` again ([`Kernel::known_type`]). Of
    /// any other term the answer means nothing.
    pub fn known_sort_id_here(&mut self, term: Id) -> Result<(Id, u32)> {
        self.here([term])?;
        let a = self.kernel.known_type(term)?;
        let u = self.kernel.sort_at(a, false)?;
        Ok((a, u))
    }

    /// The universe the type `ty` is in, under the kept telescope.
    pub fn sort_id_here(&mut self, ty: Id) -> Result<u32> {
        self.here([ty])?;
        let u = self.kernel.sort_of(ty)?;
        let sort = self.kernel.intern(Node::Sort(u));
        self.record
            .typed(&mut self.kernel, &self.telescope, ty, sort)?;
        Ok(u)
    }

    /// [`Self::equal_under`] under the kept telescope.
    pub fn equal_here(&mut self, left: &Term, right: &Term) -> Result<bool> {
        self.own();
        self.in_telescope(&[], |k, c| equal_terms(k, c, left, right))
    }

    /// `term` interned in the store the environment works in, for the
    /// `*_ids_here` comparisons: a caller comparing one term many times
    /// under one telescope interns it once.
    pub fn input_here(&mut self, term: &Term) -> Result<Id> {
        self.own();
        self.kernel.input_under(&self.telescope, term)
    }

    /// Run `f` on the store the environment works in. What it makes there
    /// is not of the kernel until it is taken in ([`Self::take_here`]).
    pub(crate) fn in_store<T>(&mut self, f: impl FnOnce(&mut Store) -> T) -> T {
        f(&mut self.kernel.store)
    }

    /// Extend the kept telescope by a variable of the type `ty`, with
    /// `value` where a `let` binds it, as [`Self::set_stored_telescope`]
    /// does: the variable.
    pub(crate) fn bind_stored(&mut self, ty: Id, value: Option<Id>) -> Result<Id> {
        let at = self.telescope.variables.len();
        self.set_stored_telescope(at, &[(ty, value)])?;
        Ok(self.telescope.variables[at])
    }

    /// Take an external term in the current store. A stored ID alone
    /// does not establish that the term is legal in this environment.
    pub(crate) fn take_here(
        &mut self,
        prepare: impl FnOnce(&mut Store) -> Result<Id>,
    ) -> Result<Id> {
        let id = prepare(&mut self.kernel.store)?;
        self.own();
        self.kernel.take(&self.telescope, id)
    }

    /// That `ids`, terms that came from here, stand under the kept
    /// telescope: it may have changed since.
    fn here<const N: usize>(&mut self, ids: [Id; N]) -> Result<()> {
        self.own();
        (ids.into_iter()).try_for_each(|id| {
            self.kernel.check_scope(id, self.telescope.level_params)?;
            self.kernel.stands_under(&self.telescope, id)
        })
    }

    /// `id`, which came from here, under binders for the last `n` variables
    /// of the kept telescope.
    pub(crate) fn bind_here(&mut self, id: Id, n: usize) -> Result<Id> {
        self.own();
        let from = self.telescope.variables.len().saturating_sub(n);
        let variables = &self.telescope.variables[from..];
        self.kernel.close(id, variables, 0)
    }

    /// [`Self::check_here`] at interned terms, with no extra entries.
    pub fn check_ids_here(&mut self, term: Id, ty: Id) -> Result<()> {
        self.here([term, ty])?;
        self.kernel.check(term, ty)?;
        self.record
            .typed(&mut self.kernel, &self.telescope, term, ty)
    }

    /// Two interned types, each well formed, equal under the kept
    /// telescope.
    pub fn equal_types_here(&mut self, a: Id, b: Id) -> Result<bool> {
        self.here([a, b])?;
        let k = &mut self.kernel;
        k.sort_of(a)?;
        k.sort_of(b)?;
        let equal = k.equal(a, b)?;
        if equal {
            self.record.equal(k, &self.telescope, a, b)?;
        }
        Ok(equal)
    }

    /// [`Self::equal_here`] at interned terms ([`Self::input_here`]).
    pub fn equal_ids_here(&mut self, left: Id, right: Id) -> Result<bool> {
        self.here([left, right])?;
        let equal = equal_ids(&mut self.kernel, left, right)?;
        if equal {
            (self.record).equal(&mut self.kernel, &self.telescope, left, right)?;
        }
        Ok(equal)
    }

    /// [`Self::first_equal_here`] at interned terms that are all known to
    /// have a type. They are not checked again, so the answer is only a hint
    /// for what to prove.
    pub fn first_known_equal_here(
        &mut self,
        target: Id,
        candidates: &[Id],
    ) -> Result<Option<usize>> {
        self.here([target])?;
        let (k, telescope) = (&mut self.kernel, &self.telescope);
        let ty = k.known_type(target)?;
        let form = k.form(target);
        let mut same = |u: Id| {
            if form.is_some_and(|f| k.form(u).is_some_and(|g| f != g)) {
                return Ok(false);
            }
            k.stands_under(telescope, u)?;
            let t = k.known_type(u)?;
            Ok::<_, String>(k.equal(t, ty)? && k.equal(u, target)?)
        };
        let equal = (candidates.iter()).position(|&u| same(u).unwrap_or(false));
        if let Some(i) = equal {
            self.record.equal(k, telescope, candidates[i], target)?;
        }
        Ok(equal)
    }

    /// [`Self::first_equal_under`] under the kept telescope.
    pub fn first_equal_here(
        &mut self,
        target: &Term,
        candidates: &[Term],
    ) -> Result<Option<usize>> {
        self.own();
        self.in_telescope(&[], |k, c| first_equal(k, c, target, candidates))
    }

    /// [`Self::whnf_opaque_under`] under the kept telescope.
    pub fn whnf_opaque_here(&mut self, term: &Term) -> Result<Term> {
        self.own();
        self.in_telescope(&[], |k, c| whnf_opaque(k, c, term))
    }

    /// Syntactic search hint. Inspect a checked prefix without importing
    /// bodies or making search depend on which names were used earlier.
    pub(crate) fn transparent_predicate(&mut self, name: &str, arity: usize) -> bool {
        if let Some(d) = self.kernel.checked_defs.get(name) {
            if d.opaque_body {
                return false;
            }
            let mut ty: &Term = &d.r#type;
            for _ in 0..arity {
                let Term::Pi { body, .. } = ty else {
                    return false;
                };
                ty = body;
            }
            return matches!(
                ty,
                Term::Sort {
                    level: crate::proof_kernel::Level::Num(0)
                }
            );
        }
        let Some(d) = self.kernel.definitions.get(name) else {
            return false;
        };
        if d.opaque {
            return false;
        }
        let mut ty = d.ty;
        self.own();
        for _ in 0..arity {
            let Node::Pi(_, body) = self.kernel.node(ty) else {
                return false;
            };
            ty = body;
        }
        matches!(self.kernel.node(ty), Node::Sort(0))
    }

    /// The type of the definition `name`, in the store worked in; `None`
    /// when no such definition is admitted.
    pub(crate) fn statement(&mut self, name: &str) -> Option<Id> {
        self.own();
        self.kernel.read_in(name).ok()?;
        Some(self.kernel.definitions.get(name)?.ty)
    }

    /// The value of the definition `name`, in the store worked in; `None`
    /// when no transparent definition of that name is admitted.
    pub(crate) fn transparent_value(&mut self, name: &str) -> Option<Id> {
        self.own();
        self.kernel.read_in(name).ok()?;
        let d = self.kernel.definitions.get(name)?;
        (!d.opaque).then_some(d.value)
    }

    /// `term`, an application of the definition `name`, with `name`
    /// unfolded once and the head then reduced as
    /// [`Self::whnf_opaque_here`] does.
    pub fn whnf_unfolding_here(&mut self, term: &Term, name: &str) -> Result<Term> {
        let term = self.input_here(term)?;
        let result = self.whnf_unfolding_id_here(term, name)?;
        self.kernel.output_under(&self.telescope, result)
    }

    /// As in check_ids_here, the term has already passed input or take.
    pub(crate) fn whnf_unfolding_id_here(&mut self, term: Id, name: &str) -> Result<Id> {
        self.whnf_unfolding_with_id_here(term, name, &[])
    }

    /// The same, where each argument numbered in `with` that is a definition
    /// is unfolded once too.
    pub(crate) fn whnf_unfolding_with_id_here(
        &mut self,
        term: Id,
        name: &str,
        with: &[usize],
    ) -> Result<Id> {
        self.here([term])?;
        let k = &mut self.kernel;
        let (head, mut args) = k.spine(term);
        if !matches!(k.node(head), Node::Constant(n, _) if n == name) {
            return Err(format!("not an application of `{name}`"));
        }
        for &i in with {
            let Some(&arg) = args.get(i) else { break };
            let (head, of) = k.spine(arg);
            if let Some(value) = opened(k, head)? {
                args[i] = k.apps(value, &of);
            }
        }
        let Some(value) = opened(k, head)? else {
            return Err(format!("`{name}` is not a definition to unfold"));
        };
        let body = k.apps(value, &args);
        whnf_opaque_id(k, body)
    }

    /// The weak head normal form of a term under the kept telescope, which
    /// types it.
    pub(crate) fn whnf_id_here(&mut self, term: Id) -> Result<Id> {
        self.here([term])?;
        self.kernel.infer(term)?;
        self.kernel.whnf(term)
    }

    /// The constant at the head of a term.
    pub(crate) fn head_constant(&self, term: Id) -> Option<String> {
        let (head, _) = self.kernel.spine(term);
        match self.kernel.node(head) {
            Node::Constant(name, _) => Some(name.to_string()),
            _ => None,
        }
    }

    pub(crate) fn whnf_opaque_id_here(&mut self, term: Id) -> Result<Id> {
        self.here([term])?;
        whnf_opaque_id(&mut self.kernel, term)
    }

    /// [`Self::check_in_context`] under a telescope with `let` entries:
    /// each entry a type and, for a defined variable, its value.
    pub fn check_under(
        &mut self,
        entries: &[(Term, Option<Term>)],
        term: &Term,
        ty: &Term,
    ) -> Result<()> {
        self.own();
        let context = self.checked_entries(entries.iter().map(|(d, v)| (d, v.as_ref())))?;
        check_judgements(&mut self.kernel, &context, [(term, ty)])
    }

    /// [`Self::equal_in_context`] under a telescope with `let` entries.
    pub fn equal_under(
        &mut self,
        entries: &[(Term, Option<Term>)],
        left: &Term,
        right: &Term,
    ) -> Result<bool> {
        self.own();
        let context = self.checked_entries(entries.iter().map(|(d, v)| (d, v.as_ref())))?;
        equal_terms(&mut self.kernel, &context, left, right)
    }

    /// [`Self::first_equal_in_context`] under a telescope with `let` entries.
    pub fn first_equal_under(
        &mut self,
        entries: &[(Term, Option<Term>)],
        target: &Term,
        candidates: &[Term],
    ) -> Result<Option<usize>> {
        self.own();
        let context = self.checked_entries(entries.iter().map(|(d, v)| (d, v.as_ref())))?;
        first_equal(&mut self.kernel, &context, target, candidates)
    }

    /// [`Self::whnf_opaque_in_context`] under a telescope with `let` entries.
    pub fn whnf_opaque_under(
        &mut self,
        entries: &[(Term, Option<Term>)],
        term: &Term,
    ) -> Result<Term> {
        self.own();
        let context = self.checked_entries(entries.iter().map(|(d, v)| (d, v.as_ref())))?;
        whnf_opaque(&mut self.kernel, &context, term)
    }

    pub fn check_proof(&mut self, term: Term, proposition: Term) -> Result<CheckedProof> {
        self.own();
        let ty = self.kernel.input(&proposition)?;
        if self.kernel.sort_of(ty)? != 0 {
            return Err("the expected proposition does not have type Prop".into());
        }
        self.check(term, proposition).map(CheckedProof)
    }
    pub fn check(&mut self, term: Term, ty: Term) -> Result<CheckedTerm> {
        self.own();
        let input_type = self.kernel.input(&ty)?;
        let input_term = self.kernel.input(&term)?;
        self.kernel.check_scope(input_type, 0)?;
        self.kernel.check_scope(input_term, 0)?;
        self.kernel.check(input_term, input_type)?;
        Ok(CheckedTerm {
            inductives: self.inductives.clone(),
            definitions: self.definitions.clone(),
            reserved: self.reserved.clone(),
            term,
            ty,
        })
    }
}

/// `context` extended by a variable of type `domain`, checked to be a
/// type, defined as `value`, checked to have it, where one is given.
fn check_entry(
    k: &mut Kernel,
    context: &mut Context,
    domain: &Term,
    value: Option<&Term>,
) -> Result<()> {
    check_entry_with(k, context, domain, value, Kernel::input_under)
}

fn check_entry_with<T>(
    k: &mut Kernel,
    context: &mut Context,
    domain: &T,
    value: Option<&T>,
    input: impl Fn(&mut Kernel, &Context, &T) -> Result<Id>,
) -> Result<()> {
    let domain = input(k, context, domain)?;
    k.sort_of(domain)?;
    let value = match value {
        Some(value) => {
            let value = input(k, context, value)?;
            let inferred = k.infer(value)?;
            if !k.equal(inferred, domain)? {
                return Err(WRONG_ENTRY.into());
            }
            Some(value)
        }
        None => None,
    };
    k.bind(context, domain, value)
}

/// Open judgements `term : ty` under `context`.
fn check_judgements<'t>(
    k: &mut Kernel,
    context: &Context,
    judgements: impl IntoIterator<Item = (&'t Term, &'t Term)>,
) -> Result<()> {
    for (term, ty) in judgements {
        let expected = k.input_under(context, ty)?;
        k.sort_of(expected)?;
        let value = k.input_under(context, term)?;
        let inferred = k.infer(value)?;
        if !k.equal(inferred, expected)? {
            return Err(WRONG_VALUE.into());
        }
    }
    Ok(())
}

/// Two open terms of equal types, equal under `context`.
fn equal_terms(k: &mut Kernel, context: &Context, left: &Term, right: &Term) -> Result<bool> {
    let left = k.input_under(context, left)?;
    let right = k.input_under(context, right)?;
    equal_ids(k, left, right)
}

fn equal_ids(k: &mut Kernel, left: Id, right: Id) -> Result<bool> {
    let left_type = k.infer(left)?;
    let right_type = k.infer(right)?;
    Ok(k.equal(left_type, right_type)? && k.equal(left, right)?)
}

/// The first of `candidates` definitionally equal to `target`; one that
/// does not type check is passed over.
fn first_equal(
    k: &mut Kernel,
    context: &Context,
    target: &Term,
    candidates: &[Term],
) -> Result<Option<usize>> {
    let target = k.input_under(context, target)?;
    k.infer(target)?;
    for (i, c) in candidates.iter().enumerate() {
        let Ok(c) = k.input_under(context, c) else {
            continue;
        };
        if checked_equal(k, c, target) {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

/// Whether `candidate` type checks and equals `target`, which does.
fn checked_equal(k: &mut Kernel, candidate: Id, target: Id) -> bool {
    let same = (k.infer(candidate)).and_then(|_| k.equal(candidate, target));
    same.unwrap_or(false)
}

/// The head normal form of an open term, unfolding no named definition.
fn whnf_opaque(k: &mut Kernel, context: &Context, term: &Term) -> Result<Term> {
    let term = k.input_under(context, term)?;
    let head = whnf_opaque_id(k, term)?;
    k.output_under(context, head)
}

/// The value of the constant `head`, a definition that is not opaque.
fn opened(k: &mut Kernel, head: Id) -> Result<Option<Id>> {
    let Node::Constant(name, levels) = k.node(head) else {
        return Ok(None);
    };
    let name = name.to_string();
    k.read_in(&name)?;
    match k.definitions.get(name.as_str()) {
        Some(d) if !d.opaque => {
            let value = d.value;
            k.at_levels(value, levels).map(Some)
        }
        _ => Ok(None),
    }
}

fn whnf_opaque_id(k: &mut Kernel, term: Id) -> Result<Id> {
    k.infer(term)?;
    k.head_without_definitions(term)
}

/// Check the entire environment and final judgement. Used for comparison;
/// compiler integration retains the environment and checked judgement instead.
pub fn check(request: &Request) -> Result<()> {
    let mut env = CheckedLogicEnv::with_inductives(&request.inductives, vec![])?;
    env.reserve(&request.reserved);
    for d in &request.definitions {
        env.admit(d.clone())?;
    }
    env.all_inductives_admitted()?;
    let context = Context {
        level_params: request.level_params,
        ..Context::default()
    };
    let term = env.kernel.input_under(&context, &request.term)?;
    let ty = env.kernel.input_under(&context, &request.r#type)?;
    env.kernel.check(term, ty)
}

#[cfg(test)]
mod quotient_tests {
    use super::*;
    fn quotient(k: &mut Kernel, name: &str, a: &str, b: &str) -> BigUint {
        let term = Term::App {
            r#fn: Box::new(Term::App {
                r#fn: Box::new(Term::Constant {
                    name: name.into(),
                    levels: vec![],
                }),
                arg: Box::new(Term::Nat { value: a.into() }),
            }),
            arg: Box::new(Term::Nat { value: b.into() }),
        };
        let e = k.input(&term).unwrap();
        let v = k.whnf(e).unwrap();
        match k.node(v) {
            Node::Nat(n) => k.number(n).into_owned(),
            other => panic!("{name} {a} {b} reduced to {other:?}"),
        }
    }

    /// The Rust kernel's prelude definitions of `Nat.mod`/`Nat.div` (which
    /// the native fast path is keyed on) are the Lean model's, as exported.
    #[test]
    fn quotient_definitions_are_the_exported_prelude() {
        let ours = prelude::quotient_definitions();
        let exported = &crate::chapter13::prelude().definitions;
        for q in &ours {
            assert_eq!(
                exported.iter().find(|d| d.name == q.name),
                Some(q),
                "{}",
                q.name
            );
        }
    }

    /// Native division agrees with unfolding the prelude definitions.
    /// Unfolding a 128-bit quotient nests one reduction per bit, deeper than
    /// a test thread's default stack in a debug build, so it runs on its own.
    #[test]
    fn native_quotients_agree_with_the_definitions() {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(agree)
            .unwrap()
            .join()
            .unwrap();
    }
    fn agree() {
        let mut native = Kernel::default();
        let mut unfolded = Kernel {
            unfold_native: true,
            ..Kernel::default()
        };
        for d in prelude::quotient_definitions().into_iter().map(Arc::new) {
            native.admit(&d).unwrap();
            unfolded.admit(&d).unwrap();
        }
        for name in [
            "Nat.mod",
            "Nat.div",
            "Nat.modGo",
            "Nat.divGo",
            "Nat.bitwiseGo",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
        ] {
            assert!(native.definitions.get(name).unwrap().native, "{name}");
        }
        let mut cases: Vec<(String, String)> = vec![];
        for a in 0..=40u32 {
            for b in 0..=12u32 {
                cases.push((a.to_string(), b.to_string()));
            }
        }
        for (a, b) in [
            ("18446744073709551615", "7"),
            ("340282366920938463463374607431768211455", "4294967296"),
            ("1000000007", "1000000007"),
            ("1000000006", "1000000007"),
            ("12345678901234567890", "0"),
            ("4294967296", "65536"),
        ] {
            cases.push((a.into(), b.into()));
        }
        for (a, b) in &cases {
            for name in ["Nat.mod", "Nat.div", "Nat.land", "Nat.lor", "Nat.xor"] {
                let fast = quotient(&mut native, name, a, b);
                let slow = quotient(&mut unfolded, name, a, b);
                assert_eq!(fast, slow, "{name} {a} {b}");
            }
        }
    }

    /// A kernel with the prelude's operations on lists, each as `change`
    /// leaves it.
    fn with_lists(unfold_native: bool, change: impl Fn(&mut Definition)) -> Kernel {
        let mut k = Kernel {
            unfold_native,
            ..Kernel::default()
        };
        let prelude = crate::chapter13::prelude();
        let list = prelude.inductives.iter().filter(|i| i.name == "List");
        k.admit_inductives(list).unwrap();
        for d in prelude.definitions.iter() {
            let mut d = d.clone();
            change(&mut d);
            let name = d.name.clone();
            let admitted = k.admit(&Arc::new(d));
            // the others may need more of the prelude than is here
            assert!(admitted.is_ok() || !name.starts_with("List."), "{name}");
            if name == "List.replicate" {
                break;
            }
        }
        k
    }
    fn constant(name: &str, levels: &[u32]) -> Term {
        Term::Constant {
            name: name.into(),
            levels: levels.iter().copied().map(Level::Num).collect(),
        }
    }
    fn call(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
        args.into_iter().fold(f, |f, a| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a),
        })
    }
    fn nat() -> Term {
        constant("Nat", &[])
    }
    fn number(n: u64) -> Term {
        Term::Nat {
            value: n.to_string(),
        }
    }
    fn of_nat(name: &str, a: Term, b: Term) -> Term {
        call(constant(name, &[]), [a, b])
    }
    fn lam(domain: Term, body: Term) -> Term {
        Term::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }
    fn bound(index: u32) -> Term {
        Term::Bound { index }
    }
    fn let_in(ty: Term, value: Term, body: Term) -> Term {
        Term::LetE {
            r#type: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        }
    }
    /// An operation on lists of elements of type `of`.
    fn on_list(of: Term, name: &str, args: impl IntoIterator<Item = Term>) -> Term {
        call(constant(name, &[1]), [of].into_iter().chain(args))
    }
    fn list_op(name: &str, args: impl IntoIterator<Item = Term>) -> Term {
        on_list(nat(), name, args)
    }
    fn nats() -> Term {
        call(constant("List", &[1]), [nat()])
    }
    /// The element of `list` at `i`. No rule looks at the proof of its bound.
    fn read(list: Term, i: u64) -> Term {
        list_op("List.get", [list, number(i), number(0)])
    }
    /// The numeral that `t` computes to, if it is one.
    fn value(k: &mut Kernel, t: &Term) -> Option<BigUint> {
        let e = k.input(t).unwrap();
        let v = k.whnf(e).unwrap();
        match k.node(v) {
            Node::Nat(n) => Some(k.number(n).into_owned()),
            _ => None,
        }
    }
    /// A list of up to `operations` operations, chosen by `pick`, which gives
    /// a number below the one it is asked for.
    fn some_list(pick: &mut impl FnMut(u64) -> u64, operations: u64) -> Term {
        if operations == 0 {
            let end = list_op("List.Nil", []);
            return match pick(3) {
                0 => end,
                1 => list_op("List.replicate", [number(pick(5)), number(pick(50))]),
                _ => list_op("List.Cons", [number(pick(50)), end]),
            };
        }
        let l = some_list(pick, operations - 1);
        match pick(9) {
            0 | 1 => list_op("List.Cons", [number(pick(50)), l]),
            2 => list_op("List.take", [number(pick(5)), l]),
            3 => list_op("List.drop", [number(pick(4)), l]),
            4 => let_in(nats(), l, bound(0)),
            _ => {
                let i = match pick(3) {
                    0 => of_nat("Nat.add", number(pick(5)), number(pick(2))),
                    _ => number(pick(5)),
                };
                // no two of these give the same in either order
                let f = match pick(4) {
                    0 => constant("Nat.succ", &[]),
                    1 => lam(nat(), of_nat("Nat.mul", bound(0), number(3))),
                    2 => lam(nat(), number(pick(50))),
                    _ => {
                        let product = of_nat("Nat.mul", bound(0), bound(1));
                        let body = of_nat("Nat.add", product, bound(0));
                        let_in(nat(), number(2), lam(nat(), body))
                    }
                };
                list_op("List.modify", [l, i, f])
            }
        }
    }

    /// Reading an element natively gives what unfolding the prelude's
    /// definitions does, and is left to the unfolding where the element is
    /// not there.
    #[test]
    fn native_elements_agree_with_the_definitions() {
        let (mut native, mut unfolded) = (with_lists(false, |_| {}), with_lists(true, |_| {}));
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut pick = |below: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 11) % below
        };
        let mut there = 0;
        for n in 0..4000 {
            let list = some_list(&mut pick, 1 + n % 8);
            for i in 0..6 {
                let get = read(list.clone(), i);
                let fast = value(&mut native, &get);
                assert_eq!(fast, value(&mut unfolded, &get), "{list:?} at {i}");
                there += u32::from(fast.is_some());
            }
        }
        assert!(there > 4000, "{there}");
    }

    /// The elements of a list can be functions, which are then called.
    #[test]
    fn native_elements_that_are_functions_agree_with_the_definitions() {
        let function = || Term::Pi {
            domain: Box::new(nat()),
            body: Box::new(nat()),
        };
        let op = |name: &str, args: Vec<Term>| on_list(function(), name, args);
        let twice = {
            let inner = call(bound(1), [bound(0)]);
            lam(function(), lam(nat(), call(bound(1), [inner])))
        };
        let tenfold = lam(
            function(),
            lam(nat(), of_nat("Nat.mul", bound(0), number(10))),
        );
        let start = op("List.replicate", vec![number(4), constant("Nat.succ", &[])]);
        let written = |l: Term, f: &Term| op("List.modify", vec![l, number(2), f.clone()]);
        for (list, want) in [
            (written(start.clone(), &twice), 7_u32),
            (written(written(start.clone(), &tenfold), &twice), 500),
            (written(written(start, &twice), &tenfold), 50),
        ] {
            let get = op("List.get", vec![list, number(2), number(0)]);
            let called = call(get, [number(5)]);
            for unfold_native in [false, true] {
                let got = value(&mut with_lists(unfold_native, |_| {}), &called);
                assert_eq!(got, Some(want.into()));
            }
        }
    }

    /// The cost of a read does not depend on how long the list is, nor on
    /// what is past the element. Unfolding would not end for the first.
    #[test]
    fn native_reads_do_not_walk_the_list() {
        let mut k = with_lists(false, |_| {});
        let n = 1_000_000_000_000;
        let copies = list_op("List.replicate", [number(n), number(7)]);
        let seven = Some(7_u32.into());
        assert_eq!(value(&mut k, &read(copies.clone(), n - 1)), seven);
        let nine = || lam(nat(), number(9));
        let written = list_op("List.modify", [copies, number(n - 2), nine()]);
        let part = list_op("List.drop", [number(n - 3), written]);
        assert_eq!(value(&mut k, &read(part.clone(), 1)), Some(9_u32.into()));
        assert_eq!(value(&mut k, &read(part, 2)), seven);
        // how long a list is known to be, as far as it is looked at
        let nil = list_op("List.replicate", [number(0), number(7)]);
        let cons = |x, rest| list_op("List.Cons", [number(x), rest]);
        let three = cons(1, cons(2, cons(3, nil)));
        let three = k.input(&three).unwrap();
        assert_eq!(k.length_up_to(three, 10_u32.into()).unwrap(), 3_u32.into());
        // a list whose rest is not known: only its first element is
        let ty = k.input(&nats()).unwrap();
        let rest = k.local(0, ty, None).unwrap();
        let cons = k.input(&list_op("List.Cons", [number(4)])).unwrap();
        let list = k.apps(cons, &[rest]);
        let modify = k.input(&list_op("List.modify", [])).unwrap();
        let get = k.input(&list_op("List.get", [])).unwrap();
        let f = k.input(&nine()).unwrap();
        for (i, known) in [(0_u32, true), (1, false)] {
            let i = k.mk_nat(i.into());
            let list = k.apps(modify, &[list, i, f]);
            let get = k.apps(get, &[list, i, i]);
            let got = k.whnf(get).unwrap();
            assert_eq!(matches!(k.node(got), Node::Nat(_)), known);
        }
    }

    /// An operation of the same name with another body, or whose body may not
    /// be seen, is not read natively.
    #[test]
    fn a_different_list_operation_is_not_native() {
        let copies = || list_op("List.replicate", [number(4), number(1)]);
        let succ = || constant("Nat.succ", &[]);
        let get = read(list_op("List.modify", [copies(), number(2), succ()]), 2);
        assert_eq!(
            value(&mut with_lists(false, |_| {}), &get),
            Some(2_u32.into())
        );
        // a `modify` that changes nothing
        let mut other = with_lists(false, |d| {
            if d.name == "List.modify" {
                let ty = Term::Sort {
                    level: Level::Num(1),
                };
                let list = |i| call(constant("List", &[1]), [bound(i)]);
                let f = Term::Pi {
                    domain: Box::new(bound(2)),
                    body: Box::new(bound(3)),
                };
                d.level_params = 0;
                d.r#type = Term::Pi {
                    domain: Box::new(ty.clone()),
                    body: Box::new(Term::Pi {
                        domain: Box::new(list(0)),
                        body: Box::new(Term::Pi {
                            domain: Box::new(nat()),
                            body: Box::new(Term::Pi {
                                domain: Box::new(f.clone()),
                                body: Box::new(list(3)),
                            }),
                        }),
                    }),
                }
                .into();
                d.value = lam(ty, lam(list(0), lam(nat(), lam(f, bound(2))))).into();
            }
        });
        let args = [nat(), copies(), number(2), succ()];
        let get = read(call(constant("List.modify", &[]), args), 2);
        assert_eq!(value(&mut other, &get), Some(1_u32.into()));
        let mut opaque = with_lists(false, |d| d.opaque_body |= d.name == "List.modify");
        let get = read(list_op("List.modify", [copies(), number(2), succ()]), 2);
        assert_eq!(value(&mut opaque, &get), None);
    }

    /// What was found of a term is used again in every scope that holds its
    /// variables: when a scope grows, and for a closed term everywhere. The
    /// first variables of two scopes, of two types, are two variables.
    #[test]
    fn a_term_is_read_once_for_every_scope() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let bool_ = k.constant("Bool");
        let x = k.intern(Node::Bound(0));
        let id = k.intern(Node::Lam(nat, x));
        let two = k.mk_nat(BigUint::from(2u32));
        let closed = k.app(id, two);

        let mut one = Context::default();
        k.bind(&mut one, nat, None).unwrap();
        let mut other = Context::default();
        k.bind(&mut other, bool_, None).unwrap();
        let mine = k.open(&one, x).unwrap();
        let theirs = k.open(&other, x).unwrap();
        assert_eq!(k.infer(mine), Ok(nat));
        assert_eq!(k.infer(theirs), Ok(bool_));

        let open = k.app(id, mine);
        for e in [closed, open] {
            assert_eq!(k.infer(e), Ok(nat));
        }
        assert_eq!(k.equal(open, mine), Ok(true));
        let found = |k: &Kernel| {
            (
                k.inferred.iter().count(),
                k.compared.iter().count(),
                k.normalized.iter().count(),
            )
        };
        let before = found(&k);
        k.bind(&mut one, bool_, None).unwrap();
        let written = k.intern(Node::Bound(1));
        let written = k.app(id, written);
        assert_eq!(k.open(&one, written), Ok(open));
        assert_eq!(k.infer(open), Ok(nat));
        assert_eq!(k.equal(open, mine), Ok(true));
        assert_eq!(found(&k), before);
    }

    /// `x + 2^64` for an open `x` reduces one unit at a time, and is
    /// compared without building the chain of `Nat.succ`.
    #[test]
    fn adding_a_large_numeral_to_a_variable_stays_shallow() {
        let mut k = Kernel::default();
        let nat = k
            .input(&Term::Constant {
                name: "Nat".into(),
                levels: vec![],
            })
            .unwrap();
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        let add = |a: Term, b: Term| Term::App {
            r#fn: Box::new(Term::App {
                r#fn: Box::new(Term::Constant {
                    name: "Nat.add".into(),
                    levels: vec![],
                }),
                arg: Box::new(a),
            }),
            arg: Box::new(b),
        };
        let x = Term::Bound { index: 0 };
        let big = |n: &str| Term::Nat { value: n.into() };
        let one = k
            .input_under(&context, &add(x.clone(), big("18446744073709551616")))
            .unwrap();
        let other = k
            .input_under(
                &context,
                &add(add(x, big("18446744073709551615")), big("1")),
            )
            .unwrap();
        assert!(k.equal(one, other).unwrap());
    }

    /// `x + 2^64` against a numeral or `y + 2^64`: every unit both sides
    /// have goes at once, and what is left is compared as before.
    #[test]
    fn comparing_an_open_sum_with_a_large_bound_takes_one_step() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        k.bind(&mut context, nat, None).unwrap();
        let &[y, x] = context.variables.as_slice() else {
            unreachable!()
        };
        let width = BigUint::one() << 64usize;
        let zero = k.mk_nat(BigUint::zero());
        let one = k.mk_nat(BigUint::one());
        let bound = k.mk_nat(width.clone());
        let above = k.mk_nat(&width + BigUint::one());
        let sum = k.add_numeral(x, width.clone());
        let other = k.add_numeral(y, width);
        let (yes, no) = (k.constant("Bool.true"), k.constant("Bool.false"));
        for (name, a, b, want) in [
            ("Nat.ble", bound, sum, Ok(yes)),
            ("Nat.ble", above, sum, Err((one, x))),
            ("Nat.ble", sum, bound, Err((x, zero))),
            ("Nat.ble", sum, other, Err((x, y))),
            ("Nat.beq", sum, bound, Err((x, zero))),
            ("Nat.beq", above, sum, Err((one, x))),
            ("Nat.beq", one, sum, Ok(no)),
        ] {
            let head = k.constant(name);
            let e = k.apps(head, &[a, b]);
            let got = k.whnf(e).unwrap();
            let want = want.unwrap_or_else(|(a, b)| k.apps(head, &[a, b]));
            assert!(got == want, "{name}");
        }
    }

    /// `x * n` and `(x + 1) * n` for a wide `n`: the kernel neither reduces
    /// nor compares them one unit of `n` at a time.
    #[test]
    fn a_product_with_a_wide_numeral_stays_shallow() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        k.bind(&mut context, nat, None).unwrap();
        let &[y, x] = context.variables.as_slice() else {
            unreachable!()
        };
        let mul = k.constant("Nat.mul");
        let wide = BigUint::one() << 64usize;
        let n = k.mk_nat(wide.clone());
        let three = k.mk_nat(3u32.into());
        let next = k.add_numeral(x, BigUint::one());
        let far = k.add_numeral(x, wide.clone());
        let mut times = |a: Id, b: Id| k.apps(mul, &[a, b]);
        let (xn, yn, next_n, far_n) = (times(x, n), times(y, n), times(next, n), times(far, n));
        let (x_far, y_far, three_far) = (times(x, far), times(y, far), times(three, far));
        let three_x = times(three, x);
        let split = k.add_numeral(three_x, wide * 3u32);
        assert!(k.equal(three_far, split).unwrap());
        for (a, b) in [
            (xn, yn),
            (next_n, xn),
            (next_n, yn),
            (far_n, next_n),
            (x_far, y_far),
            (three_far, x_far),
        ] {
            assert!(!k.equal(a, b).unwrap());
        }
    }

    /// The steps that take many units at once answer as the defining
    /// equations do. Those are unfolded here into a normal form: units over
    /// `0` or over a value stuck on `x` or `y`.
    #[test]
    fn open_sums_and_products_compare_as_their_defining_equations() {
        #[derive(Clone, PartialEq, Debug)]
        enum Stuck {
            Var(u32),
            Add(Box<Value>, Box<Stuck>),
            Mul(Box<Value>, Box<Stuck>),
        }
        type Value = (u32, Option<Stuck>);
        fn add(a: &Value, b: &Value) -> Value {
            match &b.1 {
                None => (a.0 + b.0, a.1.clone()),
                Some(s) => (
                    b.0,
                    Some(Stuck::Add(Box::new(a.clone()), Box::new(s.clone()))),
                ),
            }
        }
        fn mul(a: &Value, b: &Value) -> Value {
            let base = match &b.1 {
                None => (0, None),
                Some(s) => (
                    0,
                    Some(Stuck::Mul(Box::new(a.clone()), Box::new(s.clone()))),
                ),
            };
            (0..b.0).fold(base, |sum, _| add(&sum, a))
        }
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        k.bind(&mut context, nat, None).unwrap();
        // each term with its normal form and its value at one point
        let mut leaves: Vec<(Id, Value, u64)> = vec![];
        for (i, at) in [(0, 1009), (1, 2003)] {
            let x = context.variables[1 - i as usize];
            leaves.push((x, (0, Some(Stuck::Var(i))), at));
        }
        for n in 0..4u32 {
            leaves.push((k.mk_nat(n.into()), (n, None), n.into()));
        }
        let mut join = |a: &[(Id, Value, u64)], b: &[(Id, Value, u64)]| {
            let mut out = vec![];
            for (s, u, i) in a {
                for (t, v, j) in b {
                    let sum = k.constant("Nat.add");
                    out.push((k.apps(sum, &[*s, *t]), add(u, v), i + j));
                    let product = k.constant("Nat.mul");
                    out.push((k.apps(product, &[*s, *t]), mul(u, v), i * j));
                }
            }
            out
        };
        let mut terms = join(&leaves, &leaves);
        terms.extend(leaves.clone());
        let mut all = join(&terms, &leaves);
        all.extend(join(&leaves, &terms));
        // Terms with the same value are the ones that are hard to tell apart.
        all.sort_by_key(|t| t.2);
        let (mut same, mut different) = (0, 0);
        for (i, (s, u, at)) in all.iter().enumerate() {
            for (t, v, other) in all[i + 1..].iter().take(60) {
                let got = k.equal(*s, *t).unwrap();
                assert_eq!(got, u == v, "{u:?} and {v:?}");
                same += u32::from(got);
                different += u32::from(!got && at == other);
            }
        }
        assert!(same > 1000 && different > 1000, "{same} {different}");
    }

    /// A product or a quotient of an unknown value and a bound of a machine
    /// integer is told from another without a step for each unit.
    #[test]
    fn open_products_and_quotients_with_a_large_bound_compare_shallowly() {
        let mut k = Kernel::default();
        for d in prelude::quotient_definitions() {
            k.admit(&Arc::new(d)).unwrap();
        }
        let nat = k.constant("Nat");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        k.bind(&mut context, nat, None).unwrap();
        let &[y, x] = context.variables.as_slice() else {
            unreachable!()
        };
        let bound = k.mk_nat(BigUint::one() << 64usize);
        let below = k.mk_nat((BigUint::one() << 64usize) - BigUint::one());
        let [x1, y1] = [x, y].map(|t| k.add_numeral(t, 1u32.into()));
        for name in ["Nat.mul", "Nat.div", "Nat.mod"] {
            let f = k.constant(name);
            for (a, b) in [
                ([x, bound], [y, bound]),
                ([x, bound], [x, below]),
                ([x1, bound], [y1, bound]),
                ([bound, x], [bound, y]),
                ([bound, x], [below, x]),
                ([bound, x1], [bound, y1]),
            ] {
                let a = k.apps(f, &a);
                let b = k.apps(f, &b);
                assert!(!k.equal(a, b).unwrap(), "{name}");
                assert!(k.equal(a, a).unwrap(), "{name}");
            }
        }
    }

    #[test]
    fn subtracting_a_wide_offset_from_an_open_sum_stays_shallow() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        let x = context.variables[0];
        let width = BigUint::one() << 64usize;
        let sum = k.add_numeral(x, width.clone());
        // In the other direction, a - (x + 2^64) stays stuck on
        // x, with the outer predecessors represented compactly.
        let sub = k.constant("Nat.sub");
        let open = k.apps(sub, &[sum, sum]);
        let inner = k.apps(sub, &[sum, x]);
        let compact = k.sub_numeral(inner, width.clone());
        assert!(k.equal(open, compact).unwrap());
        assert!(!k.equal(open, x).unwrap());
        for delta in [0u32, 1, 7] {
            let less = k.sub_numeral(sum, &width - delta);
            let expected = k.add_numeral(x, delta.into());
            assert!(k.equal(less, expected).unwrap());
            let more = k.sub_numeral(sum, &width + delta);
            let expected = k.sub_numeral(x, delta.into());
            assert!(k.equal(more, expected).unwrap());
            if delta != 0 {
                assert!(!k.equal(more, less).unwrap());
            }
        }
    }

    /// A bit operation of an open value and a wide mask, compared with a
    /// different term, stays within an ordinary thread's stack.
    #[test]
    fn a_wide_mask_of_an_open_value_compares_shallowly() {
        let mut k = Kernel::default();
        for d in prelude::quotient_definitions().into_iter().map(Arc::new) {
            k.admit(&d).unwrap();
        }
        let nat = k
            .input(&Term::Constant {
                name: "Nat".into(),
                levels: vec![],
            })
            .unwrap();
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        let op = |name: &str, a: Term, b: Term| Term::App {
            r#fn: Box::new(Term::App {
                r#fn: Box::new(Term::Constant {
                    name: name.into(),
                    levels: vec![],
                }),
                arg: Box::new(a),
            }),
            arg: Box::new(b),
        };
        let x = Term::Bound { index: 0 };
        for (name, mask) in ["Nat.land", "Nat.lor", "Nat.xor"]
            .into_iter()
            .flat_map(|name| {
                [
                    "340282366920938463463374607431768211455",
                    "170141183460469231731687303715884105728",
                ]
                .map(|m| (name, Term::Nat { value: m.into() }))
            })
        {
            let one = k
                .input_under(&context, &op(name, x.clone(), mask.clone()))
                .unwrap();
            let other = k
                .input_under(&context, &op(name, mask.clone(), x.clone()))
                .unwrap();
            let _ = k.equal(one, other).unwrap();
            let zero = k.input(&Term::Nat { value: "0".into() }).unwrap();
            let _ = k.equal(one, zero).unwrap();
        }
    }

    /// A definition that is not the prelude's gets no fast path.
    #[test]
    fn a_different_definition_is_not_native() {
        let mut k = Kernel::default();
        let mut ds = prelude::quotient_definitions();
        let last = ds.iter_mut().find(|d| d.name == "Nat.div").unwrap();
        last.value = Term::Lam {
            domain: Box::new(Term::Constant {
                name: "Nat".into(),
                levels: vec![],
            }),
            body: Box::new(Term::Lam {
                domain: Box::new(Term::Constant {
                    name: "Nat".into(),
                    levels: vec![],
                }),
                body: Box::new(Term::Nat { value: "0".into() }),
            }),
        }
        .into();
        for d in ds {
            k.admit(&Arc::new(d)).unwrap();
        }
        assert!(!k.definitions.get("Nat.div").unwrap().native);
        assert_eq!(quotient(&mut k, "Nat.div", "17", "5"), BigUint::zero());
    }
}

#[cfg(test)]
mod context_tests {
    use super::*;
    fn c(name: &str) -> Term {
        Term::Constant {
            name: name.into(),
            levels: vec![],
        }
    }
    fn b(index: u32) -> Term {
        Term::Bound { index }
    }
    fn n(value: &str) -> Term {
        Term::Nat {
            value: value.into(),
        }
    }
    #[test]
    fn a_constant_lambda_checks_its_unused_domain_and_its_body() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let five = k.input(&n("5")).unwrap();
        let good = k.intern(Node::Lam(nat, five));
        let expected = k.intern(Node::Pi(nat, nat));
        assert_eq!(k.infer(good).unwrap(), expected);
        let bad_domain = k.intern(Node::Lam(five, five));
        assert!(k.infer(bad_domain).is_err());
        let bad_call = k.app(good, nat);
        let bad_body = k.intern(Node::Lam(nat, bad_call));
        assert!(k.infer(bad_body).is_err());
    }

    #[test]
    fn a_closed_suffix_can_introduce_fresh_dependencies() {
        let mut k = Kernel::default();
        // (ignored : Nat) → (A : Type) → A → A
        let nat = k.constant("Nat");
        let ty = k.sort(1).unwrap();
        let b0 = k.intern(Node::Bound(0));
        let b1 = k.intern(Node::Bound(1));
        let tail = k.intern(Node::Pi(b0, b1));
        let suffix = k.intern(Node::Pi(ty, tail));
        let full = k.intern(Node::Pi(nat, suffix));
        let f = k.local(0, full, None).unwrap();
        let five = k.input(&n("5")).unwrap();
        let partial = k.app(f, five);
        assert_eq!(k.infer(partial).unwrap(), suffix);
        let good = k.apps(f, &[five, nat, five]);
        assert_eq!(k.infer(good).unwrap(), nat);
        let bad = k.apps(f, &[five, nat, nat]);
        assert!(k.infer(bad).is_err());
    }

    #[test]
    fn skipping_closed_subterms_still_rebases_dependent_binders() {
        let mut k = Kernel::default();
        let nat = k.input(&c("Nat")).unwrap();
        let bound = k.intern(Node::Bound(0));
        let identity = k.intern(Node::Lam(nat, bound));
        let five = k.input(&n("5")).unwrap();

        assert_eq!(k.instantiate(identity, &[five]).unwrap(), identity);
        assert_eq!(k.shift(identity, 2, 0).unwrap(), identity);
        assert_eq!(k.instantiated.iter().count(), 0);
        assert_eq!(k.shifted.iter().count(), 0);

        // The first variable refers to the binder being substituted. The
        // second refers to the context beyond it, through both a let and Pi.
        let replaced = k.intern(Node::Bound(2));
        let outer = k.intern(Node::Bound(3));
        let body = k.app(replaced, outer);
        let quantified = k.intern(Node::Pi(bound, body));
        let open = k.intern(Node::Let(nat, bound, quantified));
        let rebased_body = k.app(five, replaced);
        let rebased_quantified = k.intern(Node::Pi(bound, rebased_body));
        let expected = k.intern(Node::Let(nat, five, rebased_quantified));
        assert_eq!(k.instantiate(open, &[five]).unwrap(), expected);
    }

    /// Putting several values in at once gives the term that putting them
    /// in one after another gives, the outermost first.
    #[test]
    fn values_put_in_together_are_values_put_in_one_by_one() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        // terms over up to four outer binders, some under binders and lets
        let mut terms: Vec<Id> = (0..4).map(|i| k.intern(Node::Bound(i))).collect();
        terms.push(nat);
        for round in 0..3 {
            let n = terms.len();
            for i in 0..n {
                let (a, b) = (terms[i], terms[(3 * i + round + 1) % n]);
                let c = terms[(5 * i + 2) % n];
                terms.push(match i % 4 {
                    0 => k.app(a, b),
                    1 => k.intern(Node::Lam(a, b)),
                    2 => k.intern(Node::Pi(a, b)),
                    _ => k.intern(Node::Let(a, b, c)),
                });
            }
        }
        let one_by_one = |k: &mut Kernel, e: Id, values: &[Id]| {
            let mut e = e;
            for (i, &v) in values.iter().enumerate() {
                let list = k.values.push(Values::NONE, v);
                let under = (values.len() - 1 - i) as u32;
                e = k.put_values(e, &[v], list, under).unwrap();
            }
            e
        };
        for i in 0..terms.len() {
            let values = [terms[(i + 5) % 40], terms[i % 7], terms[(2 * i + 9) % 40]];
            for n in 0..=values.len() {
                let expected = one_by_one(&mut k, terms[i], &values[..n]);
                assert_eq!(k.instantiate(terms[i], &values[..n]).unwrap(), expected);
                // the values of lets: the innermost name goes first, and its
                // value may name the ones before it
                let expected = values[..n].iter().rev().fold(terms[i], |e, &v| {
                    let list = k.values.push(Values::NONE, v);
                    k.put_values(e, &[v], list, 0).unwrap()
                });
                let lets = k.instantiate_lets(terms[i], &values[..n]).unwrap();
                assert_eq!(lets, expected);
            }
        }
    }

    /// A projection under a chain of lets reduces to the part it names, and
    /// the values that only the other part names are never put in.
    #[test]
    fn a_projection_under_lets_reduces_to_its_part_alone() {
        let mut k = Kernel::default();
        let nat = k.input(&c("Nat")).unwrap();
        let family = k.intern(Node::Lam(nat, nat));
        let three = k.input(&n("3")).unwrap();
        let mk = k.mk_constant("PSigma.mk", &[1, 1]);
        let (fst, snd) = (
            k.mk_constant("PSigma.fst", &[1, 1]),
            k.mk_constant("PSigma.snd", &[1, 1]),
        );
        let bound = |k: &mut Kernel, i| k.intern(Node::Bound(i));
        // let x = 3; let y = #1 x; let p = (x, y); let q = (p, y)
        let (b0, b1) = (bound(&mut k, 0), bound(&mut k, 1));
        let y = k.app(b1, b0);
        let p = k.apps(mk, &[nat, family, b1, b0]);
        let q = k.apps(mk, &[nat, family, b0, b1]);
        let lets = |k: &mut Kernel, body| {
            [q, p, y, three]
                .iter()
                .fold(body, |body, &v| k.intern(Node::Let(nat, v, body)))
        };
        let outer = k.apps(fst, &[nat, family, b0]);
        let inner = k.apps(fst, &[nat, family, outer]);
        let body = lets(&mut k, inner);
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        let body = k.open(&context, body).unwrap();
        assert_eq!(k.whnf(body).unwrap(), three);
        // the value of `y`, which only the other parts name, is a new term
        let before = k.store.counts();
        let y_whole = k.app(context.variables[0], three);
        assert!(!y_whole.reach().within(before));
        let second = k.apps(snd, &[nat, family, outer]);
        let body = lets(&mut k, second);
        let body = k.open(&context, body).unwrap();
        assert_eq!(k.whnf(body).unwrap(), y_whole);
    }

    /// Forgetting a value forgets every list that holds it, and a list made
    /// later never takes a forgotten one's number.
    #[test]
    fn a_forgotten_list_of_values_is_never_found_again() {
        let mut lists = ValueLists::default();
        let mut store = Store::new();
        let near = store.constant("near", &[]);
        let some = store.counts();
        let far = store.constant("far", &[]);
        let kept = lists.push(Values::NONE, near);
        let gone = lists.push(kept, far);
        let after = lists.push(gone, near);
        lists.index.forget_past(some);
        assert_eq!(lists.index.iter().count(), 1);
        assert!(lists.push(Values::NONE, near) == kept);
        let again = lists.push(kept, far);
        assert!(again != gone && again != after);
    }

    #[test]
    fn open_contexts_check_dependent_and_unused_domains() {
        let cases = [
            (vec![c("Nat")], b(0), c("Nat"), true),
            (vec![Term::Sort { level: 1.into() }, b(0)], b(0), b(1), true),
            (vec![Term::Sort { level: 0.into() }, b(0)], b(0), b(1), true),
            (vec![n("7")], n("0"), c("Nat"), false),
            (vec![b(0)], n("0"), c("Nat"), false),
            (vec![c("Nat"), c("Bool")], b(0), c("Nat"), false),
            (vec![c("Nat")], b(1), c("Nat"), false),
            (vec![c("Nat")], n("0"), n("1"), false),
        ];
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        for (domains, term, ty, expected) in cases {
            assert_eq!(
                env.check_in_context(&domains, &term, &ty).is_ok(),
                expected,
                "{domains:?} |- {term:?} : {ty:?}"
            );
        }
    }
}

#[cfg(test)]
mod let_tests {
    use super::*;
    fn c(name: &str) -> Term {
        Term::Constant {
            name: name.into(),
            levels: vec![],
        }
    }
    fn b(index: u32) -> Term {
        Term::Bound { index }
    }
    fn let_(ty: Term, value: Term, body: Term) -> Term {
        Term::LetE {
            r#type: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        }
    }

    #[test]
    fn comparing_operations_respects_opacity_and_distinct_bodies() {
        let mut k = Kernel::default();
        for (name, body, opaque_body) in [
            ("identity", b(0), false),
            ("same_identity", b(0), false),
            ("sealed_identity", b(0), true),
            ("constant_zero", Term::Nat { value: "0".into() }, false),
        ] {
            k.admit(&Arc::new(Definition {
                level_params: 0,
                name: name.into(),
                r#type: Term::Pi {
                    domain: Box::new(c("Nat")),
                    body: Box::new(c("Nat")),
                }
                .into(),
                value: Term::Lam {
                    domain: Box::new(c("Nat")),
                    body: Box::new(body),
                }
                .into(),
                opaque_body,
            }))
            .unwrap();
        }
        let f = k.input(&c("identity")).unwrap();
        for (name, expected) in [
            ("same_identity", true),
            ("sealed_identity", false),
            ("constant_zero", false),
        ] {
            let g = k.input(&c(name)).unwrap();
            assert_eq!(k.same_operation(f, g).unwrap(), expected);
            let n = k.mk_nat(128u32.into());
            let lhs = k.app(f, n);
            let rhs = k.app(g, n);
            assert_eq!(k.equal(lhs, rhs).unwrap(), expected);
        }
    }

    /// `x_n` and `y_n`, with `t_(i+1) = t_i + t_i` over two variables, share
    /// their halves: each pair of them is compared once, not once for each
    /// of the paths to it, of which there are more than `2^n`.
    #[test]
    fn comparing_shared_terms_asks_each_question_once() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let add = k.constant("Nat.add");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        k.bind(&mut context, nat, None).unwrap();
        let &[mut x, mut y] = context.variables.as_slice() else {
            unreachable!()
        };
        for _ in 0..60 {
            x = k.apps(add, &[x, x]);
            y = k.apps(add, &[y, y]);
        }
        assert!(!k.equal(x, y).unwrap());
    }

    /// An answer kept for one variable is not given for another in its
    /// place, which stands for something else, nor when definitions are
    /// kept folded.
    #[test]
    fn a_kept_comparison_is_of_its_variables_and_mode() {
        let mut k = Kernel::default();
        k.admit(&Arc::new(Definition {
            level_params: 0,
            name: "five".into(),
            r#type: c("Nat").into(),
            value: Term::Nat { value: "5".into() }.into(),
            opaque_body: false,
        }))
        .unwrap();
        let nat = k.constant("Nat");
        let x = k.intern(Node::Bound(0));
        let [four, five] = [4u32, 5].map(|n| k.mk_nat(n.into()));
        for (value, expected) in [
            (None, false),
            (Some(five), true),
            (Some(four), false),
            (None, false),
            (Some(five), true),
        ] {
            let mut context = Context::default();
            k.bind(&mut context, nat, value).unwrap();
            let x = k.open(&context, x).unwrap();
            assert_eq!(k.equal(x, five).unwrap(), expected);
        }
        let named = k.constant("five");
        for (folded, expected) in [(false, true), (true, false), (false, true)] {
            k.preserve_definitions = folded;
            let same = k.equal(named, five).unwrap();
            assert_eq!(same, expected);
        }
    }

    /// The type read off a term that has one is the type found by checking.
    #[test]
    fn a_type_read_is_the_type_checked() {
        let mut read = 0;
        for (name, request, _) in corpus::requests(500) {
            if !request.definitions.is_empty() || !request.inductives.is_empty() {
                continue;
            }
            let [mut checks, mut reads] = [Kernel::default(), Kernel::default()];
            let Ok(e) = checks.input(&request.term) else {
                continue;
            };
            let Ok(ty) = checks.infer(e) else {
                continue;
            };
            let e = reads.input(&request.term).unwrap();
            let known = reads.known_type(e).unwrap();
            assert_eq!(reads.output(known), checks.output(ty), "{name}");
            read += 1;
        }
        assert!(read > 500, "{read} types were read");
    }

    /// Reading a term's type is not checking the term: it is refused as
    /// before afterwards, whatever is wrong with it.
    #[test]
    fn a_type_read_leaves_the_term_unchecked() {
        let app = |f: Term, x: Term| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(x),
        };
        let wrong = || app(c("Nat.succ"), c("Bool.true"));
        let lam = |domain, body| Term::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        let pi = |domain, body| Term::Pi {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        let five = || Term::Nat { value: "5".into() };
        // `Nat`, by a function that takes no `Bool`
        let wrong_type = || app(lam(c("Nat"), c("Nat")), c("Bool.true"));
        for term in [
            wrong(),
            app(c("Nat.succ"), wrong()),
            app(app(c("Nat.add"), c("Bool.true")), five()),
            app(lam(c("Nat"), wrong()), five()),
            lam(c("Nat"), wrong()),
            lam(five(), b(0)),
            lam(wrong_type(), b(0)),
            pi(wrong_type(), c("Nat")),
            pi(c("Nat"), wrong_type()),
            let_(c("Nat"), c("Bool.true"), b(0)),
            let_(five(), five(), b(0)),
            let_(c("Nat"), five(), wrong()),
        ] {
            let mut k = Kernel::default();
            let e = k.input(&term).unwrap();
            if let Node::App(f, _) = k.node(e) {
                assert!(k.known_type(f).is_ok(), "{term:?}");
            }
            for _ in 0..2 {
                assert!(k.known_type(e).is_ok(), "{term:?}");
                assert!(k.infer(e).is_err(), "{term:?}");
            }
        }
    }

    /// A candidate refused under a binder of its own does not change what
    /// the variables of the next one mean.
    #[test]
    fn a_refused_candidate_leaves_the_context_as_it_was() {
        let five = Term::Nat { value: "5".into() };
        let refused = Term::Lam {
            domain: Box::new(c("Bool")),
            body: Box::new(Term::App {
                r#fn: Box::new(c("Nat.succ")),
                arg: Box::new(b(0)),
            }),
        };
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let entries = [(c("Nat"), Some(five.clone()))];
        let candidates = [refused, b(0)];
        let found = env.first_equal_under(&entries, &five, &candidates);
        assert_eq!(found.unwrap(), Some(1));
        env.set_telescope(0, &entries).unwrap();
        let target = env.input_here(&five).unwrap();
        let ids = candidates.map(|t| env.input_here(&t).unwrap());
        let found = env.first_known_equal_here(target, &ids);
        assert_eq!(found.unwrap(), Some(1));
    }

    /// Comparing two terms that are checked checks nothing again: not a
    /// variable's value, which holds the proofs of all the variables before.
    #[test]
    fn a_comparison_checks_nothing() {
        let mut k = Kernel::default();
        let nat = k.constant("Nat");
        let succ = k.constant("Nat.succ");
        let mut context = Context::default();
        k.bind(&mut context, nat, None).unwrap();
        for i in 0..4 {
            let value = k.app(succ, context.variables[i]);
            k.infer(value).unwrap();
            k.bind(&mut context, nat, Some(value)).unwrap();
        }
        let (first, x) = (context.variables[0], context.variables[4]);
        for e in [x, first] {
            k.infer(e).unwrap();
        }
        let checked = k.inferred.iter().count();
        assert!(!k.equal(x, first).unwrap());
        assert_eq!(k.inferred.iter().count(), checked);
        assert!(k.known_types.iter().next().is_some());
    }

    /// `let T: Type = Nat; let x: T = 5; x`: the value of `T` is unfolded
    /// to check `5 : T`, and the chain's type is `Nat`.
    #[test]
    fn a_let_bound_name_stands_for_its_value() {
        let term = let_(
            Term::Sort { level: 1.into() },
            c("Nat"),
            let_(b(0), Term::Nat { value: "5".into() }, b(0)),
        );
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        assert!(env.check(term.clone(), c("Nat")).is_ok());
        assert!(env.check(term, c("Bool")).is_err());
        // A value that does not have its annotation's type is refused.
        let wrong = let_(
            Term::Sort { level: 1.into() },
            c("Bool"),
            let_(b(0), Term::Nat { value: "5".into() }, b(0)),
        );
        assert!(env.check(wrong, c("Nat")).is_err());
    }

    /// A count that computes to `t + 1`, where `t` computes to `u + 1` and so
    /// on, as the length of a list does, takes no stack for each unit.
    #[test]
    fn a_long_count_takes_no_stack_for_each_unit() {
        let units = BigUint::from(20_000u32);
        for add in [false, true] {
            let mut k = Kernel::default();
            let (nat, zero) = (k.constant("Nat"), k.mk_nat(BigUint::zero()));
            let (one, all) = (k.mk_nat(BigUint::one()), k.mk_nat(units.clone()));
            let rest = k.intern(Node::Bound(0));
            let step = if add {
                let f = k.constant("Nat.add");
                k.apps(f, &[rest, one])
            } else {
                let f = k.constant("Nat.succ");
                k.app(f, rest)
            };
            let step = k.intern(Node::Lam(nat, step));
            let step = k.intern(Node::Lam(nat, step));
            let motive = k.intern(Node::Lam(nat, nat));
            let count = k.mk_constant("Nat.rec", &[1]);
            let count = k.apps(count, &[motive, zero, step, all]);
            let value = k.whnf(count).unwrap();
            assert!(matches!(k.node(value), Node::Nat(n) if *k.number(n) == units));
        }
    }

    /// A chain of lets, each bound once, checks in time linear in its
    /// length: each value is checked where it is bound, not again in the
    /// body.
    #[test]
    fn a_long_let_chain_checks_once_per_binding() {
        let n = 2_000;
        let mut term = b(0);
        for _ in 0..n {
            term = let_(
                c("Nat"),
                Term::App {
                    r#fn: Box::new(c("Nat.succ")),
                    arg: Box::new(b(0)),
                },
                term,
            );
        }
        term = let_(c("Nat"), Term::Nat { value: "0".into() }, term);
        // Reading a term is recursive in its depth.
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let mut env = CheckedLogicEnv::new(vec![]).unwrap();
                let start = std::time::Instant::now();
                assert!(env.check(term, c("Nat")).is_ok());
                assert!(start.elapsed() < std::time::Duration::from_secs(5));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[cfg(test)]
mod take_tests {
    use super::*;
    use proverb_store::terms::tag;

    /// A stored variable is one of the kept telescope's or it is refused: it
    /// is taken at its word on its type, so none may come from elsewhere.
    #[test]
    fn a_stored_variable_must_be_in_the_telescope() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let constant = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        env.set_telescope(0, &[(constant("Nat"), None)]).unwrap();
        let (x, nat) = (Term::Bound { index: 0 }, constant("Nat"));
        let [x, nat] = [x, nat].map(|t| env.input_here(&t).unwrap());
        env.check_ids_here(x, nat).unwrap();
        // a proof of `False` that no one gave
        let forged = |env: &mut CheckedLogicEnv, level| {
            let falsehood = env.input_here(&constant("False")).unwrap();
            env.take_here(|st| {
                Ok(st.mk(View::Local {
                    level,
                    r#type: falsehood,
                    value: None,
                }))
            })
        };
        for level in 0..2 {
            assert!(forged(&mut env, level).is_err());
        }
        // nor one that has gone out of the telescope since
        let succ = env.input_here(&constant("Nat.succ")).unwrap();
        let next = |env: &mut CheckedLogicEnv| env.take_here(|st| Ok(st.app(succ, x)));
        let open = next(&mut env).unwrap();
        env.set_telescope(0, &[(constant("Bool"), None)]).unwrap();
        assert!(next(&mut env).is_err());
        assert!(env.check_ids_here(open, nat).is_err());
        assert!(env.check_ids_here(x, nat).is_err());
        assert_eq!(env.first_known_equal_here(nat, &[open, nat]), Ok(Some(1)));
        env.set_telescope(0, &[(constant("Nat"), None)]).unwrap();
        env.check_ids_here(open, nat).unwrap();
    }

    /// A search never compares two propositions of different forms, so none
    /// of them may be equal; what a definition stands for has no form.
    #[test]
    fn propositions_of_different_forms_are_not_equal() {
        let c = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        let app = |f: Term, a: Term| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a),
        };
        let both = |name: &str| app(app(c(name), c("True")), c("True"));
        let zero = || Term::Nat { value: "0".into() };
        let equal = Term::Constant {
            name: "Eq".into(),
            levels: vec![1.into()],
        };
        let props = [
            c("True"),
            c("False"),
            both("And"),
            both("Or"),
            app(app(c("Nat.le"), zero()), zero()),
            app(app(app(equal, c("Nat")), zero()), zero()),
            Term::Pi {
                domain: Box::new(c("True")),
                body: Box::new(c("True")),
            },
        ];
        let truth = Definition {
            level_params: 0,
            name: "truth".into(),
            r#type: Term::Sort { level: 0.into() }.into(),
            value: c("True").into(),
            opaque_body: false,
        };
        let mut env = CheckedLogicEnv::new(vec![truth]).unwrap();
        env.set_telescope(0, &[]).unwrap();
        let ids = props.map(|t| env.input_here(&t).unwrap());
        for (i, &a) in ids.iter().enumerate() {
            for (j, &b) in ids.iter().enumerate() {
                assert_eq!(env.kernel.form(a) == env.kernel.form(b), i == j);
                assert_eq!(env.equal_ids_here(a, b), Ok(i == j));
            }
            assert_eq!(env.first_known_equal_here(a, &ids), Ok(Some(i)));
        }
        let truth = env.input_here(&c("truth")).unwrap();
        assert_eq!(env.kernel.form(truth), None);
        assert_eq!(env.first_known_equal_here(truth, &ids), Ok(Some(0)));
    }

    /// Copies of one environment agree on what a variable is, also where a
    /// copy works over the store another opened its binders in: the same
    /// place with another type is another variable.
    #[test]
    fn copies_of_an_environment_agree_on_variables() {
        let base = CheckedLogicEnv::new(vec![]).unwrap();
        let first = |env: &mut CheckedLogicEnv, st: &mut Store, name: &str| {
            let ty = Term::Constant {
                name: name.into(),
                levels: vec![],
            };
            env.with_store(st, |env| {
                env.set_telescope(0, &[(ty.clone(), None)]).unwrap();
                let x = env.input_here(&Term::Bound { index: 0 }).unwrap();
                let ty = env.input_here(&ty).unwrap();
                assert_eq!(env.infer_sort_id_here(x).unwrap(), (ty, 1));
                x
            })
        };
        let mut st = Store::new();
        let nat = first(&mut base.fork(), &mut st, "Nat");
        let st = Arc::new(st);
        let [one, other] = ["Bool", "Nat"].map(|name| {
            let mut over = Store::over_sealed(st.clone());
            first(&mut base.fork(), &mut over, name)
        });
        assert!(one != nat);
        assert_eq!(other, nat);
    }

    #[test]
    fn stored_telescope_checks_values_and_keeps_only_the_valid_prefix() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let nat = env.kernel.store.constant("Nat", &[]);
        let zero = env.kernel.store.nat("0");
        let prev = env.kernel.store.bound(0);
        let sort = env.kernel.store.sort(0);
        let err = env
            .set_stored_telescope(
                0,
                &[(nat, Some(zero)), (nat, Some(prev)), (nat, Some(sort))],
            )
            .unwrap_err();
        assert_eq!(err, WRONG_ENTRY);
        assert_eq!(env.telescope_len(), 2);
        env.set_stored_telescope(1, &[(nat, Some(prev))]).unwrap();
        assert_eq!(env.telescope_len(), 2);
        assert!(env.set_stored_telescope(0, &[(nat, Some(prev))]).is_err());
        assert_eq!(env.telescope_len(), 0);
    }

    #[test]
    fn taking_a_stored_application_respects_later_reservations() {
        let mut env =
            CheckedLogicEnv::with_inductives(&[corpus::list_inductive()], vec![]).unwrap();
        let k = &mut env.kernel;
        let nil = k.store.constant("List.nil", &[]);
        let nat = k.store.constant("Nat", &[]);
        let app = k.store.app(nil, nat);
        assert_eq!(k.take(&Context::default(), app).unwrap(), app);
        env.reserve(&["List".into()]);
        let k = &mut env.kernel;
        let tree = stored::unfold(&k.store, app).unwrap();
        assert_eq!(
            k.take(&Context::default(), app).unwrap_err(),
            k.input(&tree).unwrap_err()
        );
    }

    #[test]
    fn a_sibling_store_must_revalidate_the_same_numeric_id() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let base = Arc::new(Store::new());
        let mut left = Store::over_sealed(base.clone());
        let mut right = Store::over_sealed(base);
        let valid = left.constant("Nat", &[]);
        let invalid = right.constant("Unknown", &[]);
        assert_eq!(valid, invalid);
        for _ in 0..2 {
            assert_eq!(
                env.with_store(&mut left, |e| e.take_here(|_| Ok(valid))),
                Ok(valid)
            );
            let err = env
                .with_store(&mut right, |e| e.take_here(|_| Ok(invalid)))
                .unwrap_err();
            assert!(err.contains("Unknown"), "{err}");
        }
    }

    /// A failed check notes the `let` at fault. The next one may work in a
    /// store without it, and fails there with an error of its own.
    #[test]
    fn a_noted_let_does_not_outlive_its_store() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let base = Arc::new(Store::new());
        let mut left = Store::over_sealed(base.clone());
        let mut unused = left.constant("Nat", &[]);
        for _ in 0..64 {
            unused = left.pi(unused, unused);
        }
        let mut right = Store::over_sealed(base);
        let check = |env: &mut CheckedLogicEnv, st: &mut Store, term: fn(&mut Store) -> Id| {
            env.with_store(st, |env| {
                let nat = env.take_here(|st| Ok(st.constant("Nat", &[]))).unwrap();
                let term = env.take_here(|st| Ok(term(st))).unwrap();
                env.check_ids_here(term, nat)
            })
        };
        let err = check(&mut env, &mut left, |st| {
            let (nat, value, body) = (st.constant("Nat", &[]), st.sort(0), st.bound(0));
            st.let_e(nat, value, body)
        });
        assert!(err.unwrap_err().contains("annotated type"));
        let err = check(&mut env, &mut right, |st| {
            let (domain, zero) = (st.constant("Nat", &[]), st.nat("0"));
            let body = st.app(zero, zero);
            st.lam(domain, body)
        });
        assert_eq!(err.unwrap_err(), "application of a non-function");
    }

    #[test]
    fn a_stored_call_keeps_the_binders_of_all_its_arguments() {
        let mut k = Kernel::default();
        let add = k.store.constant("Nat.add", &[]);
        let outer = k.store.bound(2);
        let inner = k.store.bound(0);
        for args in [[outer, inner], [inner, outer]] {
            let app = k.store.call(add, &args);
            for _ in 0..2 {
                let error = k.take(&Context::default(), app).unwrap_err();
                assert_eq!(error, "unbound logical variable");
                assert_eq!(k.binders(app), 3);
            }
        }
    }

    #[test]
    fn repeated_reads_rewrite_noncanonical_children() {
        let mut k = Kernel::default();
        let n = k.store.nat("007");
        let succ = k.store.constant("Nat.succ", &[]);
        let app = k.store.app(succ, n);
        let canonical = k.take(&Context::default(), app).unwrap();
        assert_ne!(canonical, app);
        assert_eq!(k.take(&Context::default(), app), Ok(canonical));
    }

    #[test]
    fn a_rewritten_graph_keeps_one_result_per_distinct_node() {
        let mut k = Kernel::default();
        let mut raw = k.store.nat("007");
        let mut expected = k.mk_nat(7u32.into());
        for _ in 0..18 {
            raw = k.store.app(raw, raw);
            expected = k.store.app(expected, expected);
        }
        let mut rewritten = HashMap::default();
        assert_eq!(
            k.take_node(&Context::default(), raw, &mut rewritten),
            Ok(expected)
        );
        assert_eq!(rewritten.len(), 19);
        assert_eq!(k.take(&Context::default(), raw), Ok(expected));
    }

    #[test]
    fn taking_a_stored_numeral_uses_the_tree_literal_grammar() {
        let mut k = Kernel::default();
        for value in ["+1", "1_0", "", "00", "42"] {
            // by its symbol, as the store itself has only a numeral with
            // leading zeros or a large one
            let digits = k.store.sym(value);
            let id = Id((2 * digits.0 + 1) << 4 | tag::NAT);
            assert_eq!(
                k.take(&Context::default(), id),
                k.input(&Term::Nat {
                    value: value.into()
                })
            );
        }
    }

    #[test]
    fn a_previously_seen_constructor_can_become_reserved() {
        let name = "Marker".to_string();
        let marker = Inductive {
            level_params: 0,
            group: vec![],
            name: name.clone(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![Ctor {
                name: "Marker.mk".into(),
                r#type: Term::Constant {
                    name: name.clone(),
                    levels: vec![],
                }
                .into(),
            }],
            after: None,
        };
        let mut env = CheckedLogicEnv::with_inductives(&[marker], vec![]).unwrap();
        let ctor = Term::Constant {
            name: "Marker.mk".into(),
            levels: vec![],
        };
        let term = Term::Lam {
            domain: Box::new(Term::Sort { level: 1.into() }),
            body: Box::new(ctor),
        };
        let id = env.input_here(&term).unwrap();
        env.reserve([&name]);
        let err = env.input_here(&term).unwrap_err();
        assert_eq!(env.take_here(|_| Ok(id)), Err(err));
    }

    /// A declared proposition follows the definition it names through every
    /// way an environment grows: it is not there before that definition,
    /// and an edit to the definition checks it again.
    #[test]
    fn a_proposition_is_admitted_after_the_definition_it_names() {
        let constant = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        let definition = |name: &str, value: Term| Definition {
            level_params: 0,
            name: name.into(),
            r#type: Term::Sort { level: 0.into() }.into(),
            value: value.into(),
            opaque_body: false,
        };
        let claim = |to: &str| definition("claim", constant(to));
        // `prop Shown() { Arm => { claim() } }`
        let shown = Inductive {
            level_params: 0,
            group: vec![],
            name: "Shown".into(),
            params: 0,
            r#type: Term::Sort { level: 0.into() }.into(),
            ctors: vec![Ctor {
                name: "Shown.Arm".into(),
                r#type: Term::Pi {
                    domain: Box::new(constant("claim")),
                    body: Box::new(constant("Shown")),
                }
                .into(),
            }],
            after: Some("claim".into()),
        };
        let by_unit = Term::App {
            r#fn: Box::new(constant("Shown.Arm")),
            arg: Box::new(constant("True.intro")),
        };
        let uses = definition("uses", constant("Shown"));
        let mut st = Store::new();
        let shown = std::slice::from_ref(&shown);
        let mut before = CheckedLogicEnv::with_inductives_in(&mut st, shown, vec![]).unwrap();
        assert!(before.all_inductives_admitted().is_err());
        before.with_store(&mut st, |env| {
            assert!(env.admit(uses.clone()).is_err());
            env.admit(definition("first", constant("True"))).unwrap();
            env.admit(claim("True")).unwrap();
            env.admit(uses.clone()).unwrap();
            env.all_inductives_admitted().unwrap();
            assert!(env.check(by_unit.clone(), constant("Shown")).is_ok());
        });
        let mut edited = [
            definition("first", constant("True")),
            claim("False"),
            uses.clone(),
        ];
        let (mut after, reuse) = before.revise(&mut st, 0, edited.iter()).ok().unwrap();
        assert_eq!(reuse.count, 1);
        after.with_store(&mut st, |env| {
            env.all_inductives_admitted().unwrap();
            assert!(env.check(by_unit.clone(), constant("Shown")).is_err());
        });
        // an opaque edit before it keeps the later rows, the proposition
        // among them
        edited[0].opaque_body = true;
        edited[1] = claim("True");
        let opaque = before.revise(&mut st, 0, edited.iter());
        let (mut after, _) = opaque.ok().unwrap();
        after.with_store(&mut st, |env| {
            env.all_inductives_admitted().unwrap();
            assert!(env.check(by_unit, constant("Shown")).is_ok());
        });
        // without the definition it follows, the proposition is not admitted
        assert!(before.revise(&mut st, 0, edited[..1].iter()).is_err());
        let other = [edited[0].clone(), definition("other", constant("True"))];
        assert!(before.revise(&mut st, 0, other.iter()).is_err());
    }

    /// Two propositions change places while a definition is exchanged. Each
    /// is then still admitted after the definition that it follows.
    #[test]
    fn a_proposition_that_moved_follows_its_definition() {
        let constant = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        let definition = |name: &str, value: Term| Definition {
            name: name.into(),
            level_params: 0,
            r#type: Term::Sort { level: 0.into() }.into(),
            value: value.into(),
            opaque_body: false,
        };
        let shown = |name: &str, after: &str| Inductive {
            name: name.into(),
            level_params: 0,
            params: 0,
            r#type: Term::Sort { level: 0.into() }.into(),
            ctors: vec![Ctor {
                name: format!("{name}.Arm"),
                r#type: Term::Pi {
                    domain: Box::new(constant(after)),
                    body: Box::new(constant(name)),
                }
                .into(),
            }],
            after: Some(after.into()),
            group: vec![],
        };
        let table = |rows: &[Inductive]| {
            let mut table = LayeredVec::default();
            rows.iter().for_each(|row| table.push(row.clone()));
            table
        };
        let (first, second) = (shown("First", "one"), shown("Second", "two"));
        let rows = |edited: &str| {
            [
                definition("one", constant("True")),
                definition("uses", constant("First")),
                definition("two", constant("True")),
                definition("last", constant(edited)),
            ]
        };
        let mut st = Store::new();
        let declared = [first.clone(), second.clone()];
        let mut before = CheckedLogicEnv::with_inductives_in(&mut st, &declared, vec![]).unwrap();
        before.with_store(&mut st, |env| {
            for d in rows("True") {
                env.admit(d).unwrap();
            }
            env.all_inductives_admitted().unwrap();
        });
        let mut definitions = Definitions::default();
        rows("Second").into_iter().for_each(|d| definitions.push(d));
        let edited = LogicRows {
            inductives: vec![],
            definitions: vec![3],
        };
        let moved = table(&[second, first]);
        let places = LogicRows {
            inductives: vec![0, 1],
            definitions: vec![],
        };
        let after = before.exchange(&mut st, &moved, &definitions, &edited, &edited, &places);
        // checked again from the first definition on, both are admitted again
        let mut again = rows("Second");
        again[0].value = constant("False").into();
        let revised = after.unwrap().revise(&mut st, 0, again.iter());
        let (mut revised, _) = revised.ok().unwrap();
        revised.all_inductives_admitted().unwrap();
    }

    /// A term made in the store outside the kernel is taken in: checked as
    /// a tree would be, and the same id as the kernel's own making of it.
    #[test]
    fn terms_made_in_the_store_are_taken_in() {
        let mut k = Kernel::default();
        let succ = k.store.constant("Nat.succ", &[]);
        let two = k.store.nat("2");
        let outside = k.store.app(succ, two);
        let taken = k.take(&Context::default(), outside).unwrap();
        assert_eq!(taken, outside);
        let tree = Term::App {
            r#fn: Box::new(Term::Constant {
                name: "Nat.succ".into(),
                levels: vec![],
            }),
            arg: Box::new(Term::Nat { value: "2".into() }),
        };
        assert_eq!(k.input(&tree).unwrap(), outside);
        let v = k.whnf(taken).unwrap();
        assert!(matches!(k.node(v), Node::Nat(n) if n.number() == Some(3)));
        // a numeral with leading zeros is taken in as the one without
        let zeros = k.store.nat("002");
        let app = k.store.app(succ, zeros);
        assert_eq!(k.take(&Context::default(), app).unwrap(), outside);
        // an unknown constant is refused, as in a tree
        let bad = k.store.constant("Nope", &[]);
        assert!(k.take(&Context::default(), bad).is_err());
    }
}

#[cfg(test)]
mod store_tests {
    use super::*;

    fn c(name: &str) -> Term {
        Term::Constant {
            name: name.into(),
            levels: vec![],
        }
    }
    fn app(f: Term, a: Term) -> Term {
        Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a),
        }
    }
    fn nat(n: u32) -> Term {
        Term::Nat {
            value: n.to_string(),
        }
    }

    /// `Nat.mod a b = r` by refl, as a check of a term and type.
    fn mod_is(a: u32, b: u32, r: u32) -> (Term, Term) {
        let lhs = app(app(c("Nat.mod"), nat(a)), nat(b));
        let ty = app(
            app(
                app(
                    Term::Constant {
                        name: "Eq".into(),
                        levels: vec![1.into()],
                    },
                    c("Nat"),
                ),
                lhs,
            ),
            nat(r),
        );
        let refl = app(
            app(
                Term::Constant {
                    name: "Eq.refl".into(),
                    levels: vec![1.into()],
                },
                c("Nat"),
            ),
            nat(r),
        );
        (refl, ty)
    }

    #[test]
    fn forks_share_inductive_tables_until_admission() {
        let marker = |name: &str| Inductive {
            level_params: 0,
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![Ctor {
                name: format!("{name}.mk"),
                r#type: c(name).into(),
            }],
            after: None,
            group: vec![],
        };
        let mut st = Store::new();
        let mut parent =
            CheckedLogicEnv::with_inductives_in(&mut st, &[marker("Base")], vec![]).unwrap();
        parent.share();
        let mut child = parent.fork();
        let shared = |a: &Kernel, b: &Kernel| {
            assert!(a.inductives.shares_all(&b.inductives));
            assert!(a.inductive_types.shares_all(&b.inductive_types));
            assert!(a.ctor_of.shares_all(&b.ctor_of));
        };
        shared(&parent.kernel, &child.kernel);
        child.with_store(&mut st, |env| {
            env.admit_inductive(marker("Added")).unwrap();
            env.check(c("Base.mk"), c("Base")).unwrap();
            env.check(c("Added.mk"), c("Added")).unwrap();
        });
        child.share();
        shared(&child.kernel, &child.fork().kernel);
        for name in ["Added", "Added.mk", "Added.rec"] {
            assert_eq!(child.kernel.inductive_of(name), Some("Added"));
            assert_eq!(parent.kernel.inductive_of(name), None);
        }
    }

    #[test]
    fn library_extensions_share_the_checked_directory_but_not_the_namespace() {
        let mut st = Store::new();
        let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![]).unwrap();
        env.with_store(&mut st, |env| {
            env.admit_checked(Definition {
                level_params: 0,
                name: "Alias".into(),
                r#type: Term::Sort { level: 1.into() }.into(),
                value: c("Bool").into(),
                opaque_body: false,
            })
            .unwrap();
        });
        let added = Inductive {
            level_params: 0,
            name: "Color".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![],
            after: None,
            group: vec![],
        };
        let name = added.name.clone();
        let mut child = env.fork();
        (child.with_store(&mut st, |child| child.declare([added]))).unwrap();
        assert!(Arc::ptr_eq(
            &env.kernel.checked_defs,
            &child.kernel.checked_defs
        ));
        assert!(Arc::ptr_eq(&env.definitions, &child.definitions));
        child.with_store(&mut st, |child| {
            child.check(c("Bool.true"), c("Alias")).unwrap();
            let certificate = child
                .check(c("Color"), Term::Sort { level: 1.into() })
                .unwrap();
            assert!(!certificate.belongs_to(&env));
            assert!(certificate.belongs_to(&child.fork()));
            child.reserve([&name]);
            assert!(!certificate.belongs_to(child));
        });
        assert!(!env.kernel.inductives.contains_key("Color"));
    }

    /// An environment admitted in a library's store checks in stores
    /// layered over the library, each declaration's in turn, and what one
    /// declaration's store held is never taken for another's.
    #[test]
    fn an_environment_works_in_stores_over_its_library() {
        let mut lib = Store::new();
        let mut env =
            CheckedLogicEnv::with_inductives_in(&mut lib, &[], prelude::quotient_definitions())
                .unwrap();
        let lib = Arc::new(lib);
        for round in 0..3 {
            for (a, b) in [(17, 5), (40, 7)] {
                let mut decl = Store::over_sealed(lib.clone());
                // something of this declaration's own first, so its ids
                // differ from the other declaration's
                for k in 0..round + a {
                    decl.nat(&format!("{}", 1000 + k));
                }
                let (t, ty) = mod_is(a, b, a % b);
                env.with_store(&mut decl, |e| e.check(t, ty).map(|_| ()))
                    .unwrap();
                let (t, ty) = mod_is(a, b, a % b + 1);
                assert!(env.with_store(&mut decl, |e| e.check(t, ty)).is_err());
            }
        }
    }

    /// An environment goes on when the layers that it was admitted in are
    /// merged, and still tells a layer that it never saw from its own.
    #[test]
    fn an_environment_outlives_merged_layers() {
        let mut st = Store::over_sealed(Arc::new(Store::new()));
        let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![]).unwrap();
        for d in prelude::quotient_definitions() {
            env.with_store(&mut st, |e| e.admit(d)).unwrap();
        }
        for round in 0..20 {
            let shared = st.seal();
            let mut sibling = Store::over_sealed(shared.clone());
            sibling.nat("999");
            let (t, ty) = mod_is(17, 5, 3);
            assert!(env.with_store(&mut sibling, |e| e.check(t, ty)).is_err());
            st = Store::over_sealed(shared);
            let (t, ty) = mod_is(40 + round, 7, (40 + round) % 7);
            env.with_store(&mut st, |e| e.check(t, ty)).unwrap();
        }
        assert_eq!(st.lineage().len(), 22);
    }

    fn constant(name: &str, levels: &[u32]) -> Term {
        Term::Constant {
            name: name.into(),
            levels: levels.iter().copied().map(Into::into).collect(),
        }
    }

    fn apply(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
        args.into_iter().fold(f, |f, arg| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(arg),
        })
    }

    fn numeral(n: u32) -> Term {
        Term::Nat {
            value: n.to_string(),
        }
    }

    /// `name : Nat := n`
    fn number(name: &str, n: u32) -> Definition {
        Definition {
            level_params: 0,
            name: name.into(),
            r#type: constant("Nat", &[]).into(),
            value: numeral(n).into(),
            opaque_body: false,
        }
    }

    /// `name : of = n := refl`, which holds by unfolding `of`.
    fn is_number(name: &str, of: &str, n: u32) -> Definition {
        let nat = || constant("Nat", &[]);
        Definition {
            level_params: 0,
            name: name.into(),
            r#type: apply(constant("Eq", &[1]), [nat(), constant(of, &[]), numeral(n)]).into(),
            value: apply(constant("Eq.refl", &[1]), [nat(), numeral(n)]).into(),
            opaque_body: true,
        }
    }

    const OTHER: &str = "it was checked in another environment";

    /// A trial leaves nothing behind: what it admitted is unknown again, and
    /// so is every answer about it, also of terms the store held before.
    #[test]
    fn what_a_trial_admits_is_known_only_in_it() {
        let mut st = Store::new();
        let mut env =
            CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![number("two", 2)]).unwrap();
        // the store already names `n`
        stored::intern(&mut st, &is_number("p", "n", 2).r#type).unwrap();
        let mut own = Store::over_sealed(Arc::new(st));
        env.with_store(&mut own, |e| {
            for (n, other) in [(2, 3), (3, 2), (2, 3)] {
                e.start_trial();
                e.admit(number("n", n)).unwrap();
                e.admit(is_number("p", "n", n)).unwrap();
                assert!(e.admit(is_number("q", "n", other)).is_err());
                e.admit_inductive(boxed()).unwrap();
                assert!(e.statement("n").is_some() && e.certified("p").is_some());
                e.end_trial();
                assert!(e.statement("n").is_none() && e.certified("p").is_none());
                let unknown = e.admit(is_number("p", "n", n)).unwrap_err();
                assert_eq!(unknown, "unknown logical constant n");
            }
            // the environment goes on from where it was
            e.admit(is_number("p", "two", 2)).unwrap();
            assert_eq!((e.definitions.len(), e.inductives.len()), (2, 0));
        });
    }

    /// What copies of an environment check, each in its own store, the
    /// environment admits from their certificates, and can then use.
    #[test]
    fn a_copys_checked_definitions_are_admitted_from_certificates() {
        let mut st = Store::new();
        let mut env =
            CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![number("two", 2)]).unwrap();
        let base = Arc::new(st);
        let mut made = vec![];
        for (n, name) in [(2, "a"), (2, "b")] {
            let mut own = Store::over_sealed(base.clone());
            own.nat(&format!("{}", 100 + made.len()));
            let mut copy = env.fork();
            let (helper, proof) = (format!("{name}.helper"), format!("{name}.proof"));
            copy.with_store(&mut own, |e| {
                e.admit(number(&helper, n)).unwrap();
                e.admit(is_number(name, "two", n)).unwrap();
                e.admit(is_number(&proof, &helper, n)).unwrap();
            });
            for d in [&helper, name, &proof] {
                made.push(copy.certified(d).unwrap());
            }
        }
        let mut st = Store::over_sealed(base);
        env.with_store(&mut st, |e| {
            // its helper is not here yet
            assert_eq!(e.admit_certified(&made[2]).unwrap_err(), OTHER);
            for d in &made {
                e.admit_certified(d).unwrap();
            }
            let again = e.admit_certified(&made[0]).unwrap_err();
            assert_eq!(again, "duplicate logical definition a.helper");
            e.admit(is_number("after", "b.helper", 2)).unwrap();
            assert!(e.admit(is_number("wrong", "b.helper", 3)).is_err());
        });
    }

    /// `Boxed`, after `n`, with the one constructor `mk : n = 2 -> Boxed`.
    fn boxed() -> Inductive {
        let two = [constant("Nat", &[]), constant("n", &[]), numeral(2)];
        Inductive {
            level_params: 0,
            group: vec![],
            name: "Boxed".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![Ctor {
                name: "Boxed.mk".into(),
                r#type: Term::Pi {
                    domain: Box::new(apply(constant("Eq", &[1]), two)),
                    body: Box::new(constant("Boxed", &[])),
                }
                .into(),
            }],
            after: Some("n".into()),
        }
    }

    /// A type declared after a definition stands for what that definition
    /// was: a certificate that names only the type is refused where the type
    /// was admitted after another definition, and accepted in every copy of
    /// the environment that admitted it, whatever was declared there since.
    #[test]
    fn a_certificate_counts_what_its_types_name() {
        let boxed = boxed();
        // `made : Boxed`, which names `n` through `Boxed` alone
        let made = Definition {
            level_params: 0,
            name: "made".into(),
            r#type: constant("Boxed", &[]).into(),
            value: apply(
                constant("Boxed.mk", &[]),
                [apply(
                    constant("Eq.refl", &[1]),
                    [constant("Nat", &[]), numeral(2)],
                )],
            )
            .into(),
            opaque_body: false,
        };
        let mut st = Store::new();
        let env = CheckedLogicEnv::with_inductives_in(&mut st, [&boxed], vec![]).unwrap();
        let base = Arc::new(st);
        let with_n = |n: u32| {
            let mut st = Store::over_sealed(base.clone());
            let mut env = env.fork();
            env.with_store(&mut st, |e| e.admit(number("n", n)))
                .unwrap();
            (Arc::new(st), env)
        };
        let (st, mut env) = with_n(2);
        let mut copy = env.fork();
        copy.with_store(&mut Store::over_sealed(st.clone()), |e| e.admit(made))
            .unwrap();
        let made = copy.certified("made").unwrap();

        let (st3, mut other) = with_n(3);
        let refused = other.with_store(&mut Store::over_sealed(st3), |e| e.admit_certified(&made));
        assert_eq!(refused.unwrap_err(), OTHER);
        env.with_store(&mut Store::over_sealed(st), |e| {
            e.admit_inductive(corpus::list_inductive()).unwrap();
            e.admit_certified(&made).unwrap();
        });
    }

    /// A certificate speaks for the definitions, inductive types and
    /// reserved names it was made with, and for no others.
    #[test]
    fn a_certificate_from_another_environment_is_refused() {
        let env = |st: &mut Store, d: Definition| {
            CheckedLogicEnv::with_inductives_in(st, &[], vec![d]).unwrap()
        };
        let mut st = Store::new();
        let original = env(&mut st, number("two", 2));
        let base = Arc::new(st);
        let mut own = Store::over_sealed(base.clone());
        let mut copy = original.fork();
        copy.with_store(&mut own, |e| e.admit(is_number("p", "two", 2)))
            .unwrap();
        let p = copy.certified("p").unwrap();

        // a different `two`, under which `p` is false
        let mut st = Store::new();
        let mut other = env(&mut st, number("two", 3));
        let refused = other.with_store(&mut st, |e| e.admit_certified(&p));
        assert_eq!(refused.unwrap_err(), OTHER);

        // copies that then define one name differently
        let mut left = original.fork();
        let mut right = original.fork();
        let mut own = Store::over_sealed(base.clone());
        left.with_store(&mut own, |e| {
            e.admit(number("n", 2)).unwrap();
            e.admit(is_number("q", "n", 2)).unwrap();
        });
        let mut own = Store::over_sealed(base.clone());
        right.with_store(&mut own, |e| {
            e.admit(number("n", 3)).unwrap();
            let q = left.certified("q").unwrap();
            assert_eq!(e.admit_certified(&q).unwrap_err(), OTHER);
        });

        // a copy that reserved a name since
        let mut own = Store::over_sealed(base);
        let mut reserved = original.fork();
        reserved.reserve([&"Hidden".to_string()]);
        let refused = reserved.with_store(&mut own, |e| e.admit_certified(&p));
        assert_eq!(refused.unwrap_err(), OTHER);
    }

    /// Two environments define `alias` with the same text over different
    /// `n`. Neither it nor what names it moves from one to the other.
    #[test]
    fn a_certificate_counts_the_definition_and_not_its_text() {
        let mut st = Store::new();
        let base = CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![]).unwrap();
        let st = Arc::new(st);
        let alias = Definition {
            level_params: 0,
            value: constant("n", &[]).into(),
            ..number("alias", 0)
        };
        let with_n = |n: u32| {
            let (mut env, mut own) = (base.fork(), Store::over_sealed(st.clone()));
            env.with_store(&mut own, |e| e.admit(number("n", n)))
                .unwrap();
            (env, own)
        };
        let (mut two, mut own) = with_n(2);
        two.with_store(&mut own, |e| {
            e.admit(alias.clone()).unwrap();
            e.admit(is_number("p", "alias", 2)).unwrap();
        });
        let (mut three, mut own) = with_n(3);
        three.with_store(&mut own, |e| {
            // only its value names `n`
            let its = two.certified("alias").unwrap();
            assert_eq!(e.admit_certified(&its).unwrap_err(), OTHER);
            e.admit(alias).unwrap();
            let p = two.certified("p").unwrap();
            assert_eq!(e.admit_certified(&p).unwrap_err(), OTHER);
        });
    }

    fn at(index: u32) -> Term {
        Term::Bound { index }
    }

    /// `body` under a `Pi` of each of `domains`, outermost first.
    fn pis(domains: Vec<Term>, body: Term) -> Term {
        let over = |body, domain| Term::Pi {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        domains.into_iter().rev().fold(body, over)
    }

    /// `body` under a `Lam` of each of `domains`, outermost first.
    fn lams(domains: Vec<Term>, body: Term) -> Term {
        let over = |body, domain| Term::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        domains.into_iter().rev().fold(body, over)
    }

    /// Whether what a definition unfolds to depends on the context is
    /// forgotten with the trial that admitted it. `cast` is first
    /// `fun x y h z => z` and then a cast of `z` along `h : x = y`, which
    /// goes away only where the context makes `x` and `y` equal: with
    /// `x = f a` and `y = f b`, for `a` and `b` of a type with one value and
    /// not for `a` and `b` in `Nat`.
    #[test]
    fn what_depends_on_the_context_is_forgotten_with_a_trial() {
        let nat = || constant("Nat", &[]);
        let equal = |x, y| apply(constant("Eq", &[1]), [nat(), x, y]);
        let cast = |body| {
            let domains = || vec![nat(), nat(), equal(at(1), at(0)), nat()];
            Definition {
                level_params: 0,
                name: "cast".into(),
                r#type: pis(domains(), nat()).into(),
                value: lams(domains(), body).into(),
                opaque_body: false,
            }
        };
        let motive = lams(vec![nat(), equal(at(4), at(0))], nat());
        let along = apply(
            constant("Eq.rec", &[1, 1]),
            [nat(), at(3), motive, at(0), at(2), at(1)],
        );
        // `fun f a b h z => refl : cast (f a) (f b) h z = z`
        let goes_away = |name: &str, of: Term| {
            let call = |f, x| apply(at(f), [at(x)]);
            let domains = || {
                let h = equal(call(2, 1), call(2, 0));
                vec![
                    pis(vec![of.clone()], nat()),
                    of.clone(),
                    of.clone(),
                    h,
                    nat(),
                ]
            };
            let left = apply(
                constant("cast", &[]),
                [call(4, 3), call(4, 2), at(1), at(0)],
            );
            let refl = apply(constant("Eq.refl", &[1]), [nat(), at(0)]);
            Definition {
                level_params: 0,
                name: name.into(),
                r#type: pis(domains(), equal(left, at(0))).into(),
                value: lams(domains(), refl).into(),
                opaque_body: true,
            }
        };
        let mut st = Store::new();
        let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![]).unwrap();
        env.with_store(&mut st, |e| {
            e.start_trial();
            e.admit(cast(at(0))).unwrap();
            e.admit(goes_away("p", nat())).unwrap();
            e.end_trial();
            e.admit(cast(along)).unwrap();
            e.admit(goes_away("p", constant("PUnit", &[1]))).unwrap();
            assert!(e.admit(goes_away("q", nat())).is_err());
        });
    }

    /// No certificate for what the environment did not check itself.
    #[test]
    fn a_definition_taken_as_checked_has_no_certificate() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        env.admit_checked(number("two", 2)).unwrap();
        env.admit(is_number("p", "two", 2)).unwrap();
        assert!(env.certified("two").is_none());
        assert!(env.certified("missing").is_none());
        assert!(env.certified("p").is_some());
    }

    #[test]
    #[should_panic(expected = "not in the store the kernel works in")]
    fn a_definition_admitted_in_one_declarations_store_is_not_used_in_another() {
        let mut lib = Store::new();
        let mut env = CheckedLogicEnv::with_inductives_in(&mut lib, &[], vec![]).unwrap();
        let lib = Arc::new(lib);
        let mut one = Store::over_sealed(lib.clone());
        env.with_store(&mut one, |e| {
            for d in prelude::quotient_definitions() {
                e.admit(d).unwrap();
            }
        });
        let mut other = Store::over_sealed(lib);
        let (t, ty) = mod_is(1, 2, 1);
        let _ = env.with_store(&mut other, |e| e.check(t, ty));
    }

    /// The same for a definition that names nothing new but a list of levels,
    /// and in a copy of its environment.
    #[test]
    #[should_panic(expected = "unit is not in the store the kernel works in")]
    fn a_copy_knows_the_levels_its_definitions_name() {
        let mut lib = Store::new();
        let mut env = CheckedLogicEnv::with_inductives_in(&mut lib, &[], vec![]).unwrap();
        env.with_store(&mut lib, |e| {
            e.check(constant("PUnit", &[1]), Term::Sort { level: 1.into() })
        })
        .unwrap();
        let lib = Arc::new(lib);
        let mut here = Store::over_sealed(lib.clone());
        let unit = Definition {
            level_params: 0,
            name: "unit".into(),
            r#type: Term::Sort { level: 5.into() }.into(),
            value: constant("PUnit", &[5]).into(),
            opaque_body: false,
        };
        env.with_store(&mut here, |e| e.admit(unit)).unwrap();
        let mut other = Store::over_sealed(lib);
        let (t, ty) = (constant("unit", &[]), Term::Sort { level: 5.into() });
        let _ = env.fork().with_store(&mut other, |e| e.check(t, ty));
    }

    /// The same for an inductive type, also where its own type, `Type`, is
    /// in what the stores share: its constructors' types are not.
    #[test]
    #[should_panic(expected = "Two is not in the store the kernel works in")]
    fn an_inductive_admitted_in_one_declarations_store_is_not_used_in_another() {
        let holder = |name: &str, field: Term| Inductive {
            level_params: 0,
            group: vec![],
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![Ctor {
                name: format!("{name}.mk"),
                r#type: pis(vec![field], constant(name, &[])).into(),
            }],
            after: None,
        };
        let mut lib = Store::new();
        let one = [holder("One", constant("Nat", &[]))];
        let mut env = CheckedLogicEnv::with_inductives_in(&mut lib, &one, vec![]).unwrap();
        let lib = Arc::new(lib);
        let mut here = Store::over_sealed(lib.clone());
        let two = [constant("Nat", &[]), numeral(2), numeral(2)];
        let is_two = apply(constant("Eq", &[1]), two);
        env.with_store(&mut here, |e| e.admit_inductive(holder("Two", is_two)))
            .unwrap();
        let mut other = Store::over_sealed(lib);
        let (t, ty) = (numeral(1), constant("Nat", &[]));
        let _ = env.with_store(&mut other, |e| e.check(t, ty));
    }
}

#[cfg(test)]
mod edit_tests {
    use super::*;

    fn var(index: u32) -> Term {
        Term::Bound { index }
    }
    fn apply(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
        args.into_iter().fold(f, |f, a| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a),
        })
    }
    fn call(name: &str, levels: &[u32], args: impl IntoIterator<Item = Term>) -> Term {
        let f = Term::Constant {
            name: name.into(),
            levels: levels.iter().copied().map(Into::into).collect(),
        };
        apply(f, args)
    }
    fn nat_ty() -> Term {
        call("Nat", &[], [])
    }
    fn nat_eq(a: Term, b: Term) -> Term {
        call("Eq", &[1], [nat_ty(), a, b])
    }
    fn pis(domains: Vec<Term>, body: Term) -> Term {
        domains.into_iter().rev().fold(body, |body, d| Term::Pi {
            domain: Box::new(d),
            body: Box::new(body),
        })
    }
    fn lams(domains: Vec<Term>, body: Term) -> Term {
        domains.into_iter().rev().fold(body, |body, d| Term::Lam {
            domain: Box::new(d),
            body: Box::new(body),
        })
    }

    /// The definition `name : Π (a b : Nat), a = b → Nat → Nat`, by `body`
    /// under those four binders.
    fn carries(name: &str, body: Term, opaque_body: bool) -> Definition {
        let tys = || vec![nat_ty(), nat_ty(), nat_eq(var(1), var(0)), nat_ty()];
        Definition {
            level_params: 0,
            name: name.into(),
            r#type: pis(tys(), nat_ty()).into(),
            value: lams(tys(), body).into(),
            opaque_body,
        }
    }
    /// The last of the four binders of [`carries`], carried along the
    /// equality before it: it reduces where the two sides are equal.
    fn carried(value: Term) -> Term {
        let motive = lams(vec![nat_ty(), nat_eq(var(4), var(0))], nat_ty());
        let args = [nat_ty(), var(3), motive, value, var(2), var(1)];
        call("Eq.rec", &[1, 1], args)
    }
    /// That `name` (from [`carries`]) gives back its last argument, for two
    /// images of members of `domain`, by reflexivity: so only if the images
    /// are equal without the proof that they are.
    fn gives_back(name: &str, domain: &Term) -> Definition {
        let image = |f: u32, x: u32| apply(var(f), [var(x)]);
        let tys = || {
            vec![
                pis(vec![domain.clone()], nat_ty()),
                domain.clone(),
                domain.clone(),
                nat_eq(image(2, 1), image(2, 0)),
                nat_ty(),
            ]
        };
        let carried = call(name, &[], [image(4, 3), image(4, 2), var(1), var(0)]);
        Definition {
            level_params: 0,
            name: "gives_back".into(),
            r#type: pis(tys(), nat_eq(carried, var(0))).into(),
            value: lams(tys(), call("Eq.refl", &[1], [nat_ty(), var(0)])).into(),
            opaque_body: true,
        }
    }
    /// Whether `env` admits each of [`gives_back`], in one environment:
    /// what the first leaves in the caches is there for the second.
    fn give_back(env: &CheckedLogicEnv, st: &mut Store, name: &str) -> [bool; 2] {
        let unit = call("PUnit", &[1], []);
        let mut env = env.fork();
        env.with_store(st, |env| {
            [unit, nat_ty()].map(|domain| {
                let mut asked = gives_back(name, &domain);
                asked.name = format!("{}_{}", asked.name, env.definitions.len());
                env.admit(asked).is_ok()
            })
        })
    }

    /// Every two members of `PUnit` are equal, so their images are; those
    /// of `Nat` are not. An edit that makes a body depend on that is
    /// followed by the same answers as a check from nothing.
    #[test]
    fn a_body_edited_to_depend_on_its_context_is_judged_anew() {
        let calls = |name: &str| call(name, &[], [var(3), var(2), var(1), var(0)]);
        let plain = || carries("first", var(0), false);
        let depends = || carries("first", carried(var(0)), false);
        let rest = || {
            vec![
                carries("second", calls("first"), false),
                carries("third", calls("second"), false),
            ]
        };
        let program = |first: Definition| [vec![first], rest()].concat();
        let mut st = Store::new();
        let old = CheckedLogicEnv::with_inductives_in(&mut st, &[], program(plain())).unwrap();
        for name in ["first", "second", "third"] {
            assert_eq!(give_back(&old, &mut st, name), [true, true]);
        }
        let edited = program(depends());
        let (new, _) = old.revise(&mut st, 0, edited.iter()).ok().unwrap();
        for name in ["first", "second", "third"] {
            assert_eq!(give_back(&new, &mut st, name), [true, false], "{name}");
        }
        // left out by one edit and declared again after it
        let none: [Definition; 0] = [];
        let (mut none, _) = old.revise(&mut st, 0, none.iter()).ok().unwrap();
        none.with_store(&mut st, |env| {
            for d in edited {
                env.admit(d).unwrap();
            }
        });
        for name in ["first", "second", "third"] {
            assert_eq!(give_back(&none, &mut st, name), [true, false], "{name}");
        }
    }

    /// Any run of edits ends in the environment made from nothing.
    #[test]
    fn edited_environments_judge_as_new_ones_do() {
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        let mut below = |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 11) as usize % n
        };
        let mut depending = 0;
        for _ in 0..60 {
            let mut st = Store::new();
            let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &[], vec![]).unwrap();
            let mut program: Vec<Definition> = vec![];
            for _ in 0..8 {
                for _ in 0..below(3) + 1 {
                    // a name not in use, or the definition to replace
                    let at = below(program.len() + 1);
                    let name = match program.get(at) {
                        Some(d) if below(3) > 0 => d.name.clone(),
                        Some(_) if below(2) == 0 => {
                            program.remove(at);
                            continue;
                        }
                        _ => format!("d{}", below(6)),
                    };
                    let mut body = match below(at + 1) {
                        0 => var(0),
                        n => call(&program[n - 1].name, &[], [var(3), var(2), var(1), var(0)]),
                    };
                    if below(3) == 0 {
                        body = carried(body);
                    }
                    let d = carries(&name, body, below(5) == 0);
                    match program.iter().position(|d| d.name == name) {
                        Some(same) if same == at => program[at] = d,
                        Some(_) => {}
                        None => program.insert(at, d),
                    }
                }
                let mut fresh_st = Store::new();
                let fresh =
                    CheckedLogicEnv::with_inductives_in(&mut fresh_st, &[], program.clone());
                let revised = env.revise(&mut st, 0, program.iter());
                let Ok(fresh) = fresh else {
                    // one that names a definition removed
                    assert!(revised.is_err());
                    continue;
                };
                env = revised.ok().unwrap().0;
                for d in &program {
                    let answers = give_back(&env, &mut st, &d.name);
                    assert_eq!(answers, give_back(&fresh, &mut fresh_st, &d.name));
                    depending += usize::from(answers == [true, false]);
                }
            }
        }
        assert!(depending > 100, "{depending}");
    }
}
