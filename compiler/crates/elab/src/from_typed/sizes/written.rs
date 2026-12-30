//! Sizes as elaboration writes them, in trees, over the declarations of an
//! [`Env`]: which types are stored, and what each equation says. The
//! equations' definitions are made from the recursor beside this, and the
//! kernel checks that they prove what is written here.

use super::super::holes::{instantiate, map_free, shift, subst_under, unshift};
use super::super::{Env, SnapShape, trees};
use super::{BY, EQUATION, Member, by_name, equation_name};
use c::tree as t_;
use c::{ShapeTree, TmTree};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::snaps;
use proverb_core::proof_kernel::Level;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The size function of the type parameter `x`.
fn function_var(x: &str) -> String {
    format!("$size::{x}")
}

/// The value an equation is about, or its field `i`.
fn value_var(i: usize) -> String {
    format!("$sized::{i}")
}

/// A field, until it is written how it is read.
const FIELD: &str = "$sized";

/// A type that has a size, as it was declared.
enum Declared<'a> {
    /// The snapshot type of a run-time struct, enum or union.
    Snapshot(&'a SnapShape),
    Logical(&'a super::super::LogicalAdt),
}

impl Declared<'_> {
    fn params(&self) -> &[String] {
        match self {
            Declared::Snapshot(d) => &d.params,
            Declared::Logical(d) => &d.params,
        }
    }

    /// The kernel's name of the constructor `i` of this type, `name`.
    fn constructor(&self, name: &str, i: usize) -> Option<String> {
        Some(match self {
            Declared::Snapshot(d) if d.is_struct && i == 0 => format!("{name}.mk"),
            Declared::Snapshot(d) if d.is_struct => return None,
            Declared::Snapshot(d) => format!("{name}.mk#{}", d.variants.get(i)?.0),
            Declared::Logical(d) => format!("{name}.{}", d.ctors.get(i)?.0),
        })
    }

    /// Each constructor's fields. One of a snapshot type names those before
    /// it by position.
    fn fields(&self) -> Vec<Vec<ShapeTree>> {
        let scalar = |t: &TmTree| match t {
            TmTree::ShapeTy { s } => (**s).clone(),
            t => ShapeTree::Scalar {
                r#type: Arc::new(t.clone()),
            },
        };
        match self {
            Declared::Snapshot(d) => (d.variants.iter())
                .map(|(_, s)| match s {
                    ShapeTree::Record { fields, .. } => {
                        fields.iter().map(|(_, s)| s.clone()).collect()
                    }
                    _ => unreachable!("a variant's payload has a record shape"),
                })
                .collect(),
            Declared::Logical(d) => (d.ctors.iter())
                .map(|(_, fields)| fields.iter().map(|(_, t)| scalar(t)).collect())
                .collect(),
        }
    }
}

/// A type whose size a program defines, or several declared together.
pub(in super::super) struct Sized {
    pub group: Vec<Member>,
    /// What others name of its definitions.
    pub names: Vec<String>,
    /// What is to be defined before them.
    pub uses: Vec<String>,
}

/// The value whose size an equation states.
pub(in super::super) enum Of<'a> {
    /// A run-time struct, by its value, with the names of its fields.
    Struct(TmTree, &'a [String]),
    /// What the constructor `ctor` makes of these fields.
    Made {
        ctor: usize,
        made: TmTree,
        fields: Vec<TmTree>,
    },
}

/// Whether types hold a value of a parameter, each by its name and the
/// parameter's position.
#[derive(Default)]
struct Asked {
    /// Those known to.
    held: BTreeSet<(String, usize)>,
    /// Those asked about in this pass.
    seen: BTreeSet<(String, usize)>,
}

impl Env {
    /// The declaration of the type the kernel names `name`.
    fn sized(&self, name: &str) -> Option<Declared<'_>> {
        if let Some(owner) = snaps::owner(name) {
            return self.snap_shapes.get(owner).map(Declared::Snapshot);
        }
        if super::super::is_reserved(name) {
            return None;
        }
        // a language item is declared by a path of its own
        let path = self.bound.iter().find(|(_, to)| *to == name);
        let path = path.map_or(name, |(path, _)| path);
        self.logical_adts.get(path).map(Declared::Logical)
    }

    /// Which parameters of the type the kernel names `name` have a size
    /// function: the type parameters of whose values a value of it holds
    /// some. None for a type without a size.
    pub(in super::super) fn size_functions(&self, name: &str) -> Option<Vec<bool>> {
        let d = self.sized(name)?;
        let n = d.params().len();
        Some((0..n).map(|i| self.stored(name, i)).collect())
    }

    /// Which argument of the type the kernel names `name` gives each of its
    /// levels; none for a level that no argument gives. What is defined with
    /// the type takes the same ones.
    fn level_slots(&self, name: &str) -> Vec<Option<usize>> {
        let Some(owner) = snaps::owner(name) else {
            return self.adt_slots(name).into_iter().map(Some).collect();
        };
        let (Some(d), Some((ps, _))) = (self.snap_shapes.get(owner), self.core_params(owner))
        else {
            return vec![];
        };
        // the levels are numbered over the whole scope of the declaration
        let names = self.runtime_level_names(ps);
        let slots = names.iter().map(|n| d.params.iter().position(|x| x == n));
        let mut slots: Vec<_> = slots.collect();
        let used = slots.iter().rposition(Option::is_some);
        slots.truncate(used.map_or(0, |last| last + 1));
        slots
    }

    /// The levels that the type the kernel names `name`, its constructors and
    /// its size take at `args`.
    pub(in super::super) fn size_levels(&self, name: &str, args: &[TmTree]) -> Vec<Level> {
        let at = |i: Option<usize>| i.and_then(|i| args.get(i));
        let slots = self.level_slots(name).into_iter();
        slots
            .map(|i| at(i).map_or(Level::Num(1), |t| self.level_of(t)))
            .collect()
    }

    /// The same slots for a definition of a size or of an equation of one.
    pub(in super::super) fn size_constant_slots(&self, c: &str) -> Option<Vec<Option<usize>>> {
        let of = match c.strip_suffix(EQUATION) {
            // of a type, or of a constructor
            Some(of) if self.sized(of).is_none() => of.rsplit_once('.')?.0,
            Some(of) => of,
            None => c.strip_suffix(BY)?,
        };
        self.sized(of)?;
        Some(self.level_slots(of))
    }

    /// The kernel's name of the type at `path`, where that type has a size.
    fn sized_name(&self, path: &str) -> Option<String> {
        if self.snap_shapes.contains_key(path) {
            return Some(snaps::type_name(path));
        }
        self.logical_adts.get(path)?;
        let name = self.bound.get(path).map_or(path, |name| name.as_str());
        self.sized(name).map(|_| name.to_string())
    }

    /// The sizes that `p` is to define because its declarations name those
    /// of the types at `paths`: of these types and of those they hold,
    /// without the ones `base` defines.
    pub(in super::super) fn sizes_named<'a>(
        &self,
        paths: impl Iterator<Item = &'a str>,
        p: &c::Program,
        base: &c::Program,
    ) -> Vec<Sized> {
        let mut left: Vec<String> = paths.filter_map(|path| self.sized_name(path)).collect();
        if left.is_empty() {
            return vec![];
        }
        let known: BTreeSet<&str> = base.definitions.iter().map(|d| d.name.as_str()).collect();
        // each by the name of the first of its group
        let mut out: BTreeMap<String, Sized> = BTreeMap::new();
        while let Some(name) = left.pop() {
            if known.contains(by_name(&name).as_str()) {
                continue;
            }
            let of = |name: &str| {
                let mut declared = p.inductives.iter().chain(base.inductives.iter());
                declared.find(|i| i.name == name)
            };
            // a type of the prelude is no declaration of either
            let declared = of(&name);
            let group = match declared {
                Some(i) if !i.group.is_empty() => i.group.clone(),
                _ => vec![name],
            };
            if out.contains_key(&group[0]) {
                continue;
            }
            let mut uses = group.clone();
            let ctors = group
                .iter()
                .filter_map(|name| of(name))
                .flat_map(|i| &i.ctors);
            for c in ctors.flat_map(|c| c.r#type.constants()) {
                if !group.iter().any(|name| name == c) && self.sized(c).is_some() {
                    uses.push(by_name(c));
                    left.push(c.to_string());
                }
            }
            let mut names = vec![];
            let mut members = vec![];
            for name in &group {
                let owner = snaps::owner(name).and_then(|o| Some((o, self.snap_shapes.get(o)?)));
                let fields = owner.filter(|(_, d)| d.is_struct).map(|(o, d)| {
                    let ShapeTree::Record { fields, .. } = &d.variants[0].1 else {
                        unreachable!("a struct's payload has a record shape");
                    };
                    fields.iter().map(|(f, _)| snaps::get_name(o, f)).collect()
                });
                let d = self.sized(name).expect("a type of a program");
                names.push(by_name(name));
                names.extend((0..).map_while(|i| Some(equation_name(&d.constructor(name, i)?))));
                if fields.is_some() {
                    names.push(equation_name(name));
                }
                members.push(Member {
                    name: name.clone(),
                    fields,
                });
            }
            let made = Sized {
                group: members,
                names,
                uses,
            };
            out.insert(group[0].clone(), made);
        }
        out.into_values().collect()
    }

    /// Whether a value of the type `name` holds one of its parameter `i`.
    fn stored(&self, name: &str, i: usize) -> bool {
        // A type holds nothing only because it holds itself, so a question
        // met again counts as no until another way to it says yes.
        let mut held = BTreeSet::new();
        loop {
            let mut asked = Asked {
                held: held.clone(),
                ..Asked::default()
            };
            if self.stores(name, i, &mut asked) {
                return true;
            }
            if asked.held == held {
                return false;
            }
            held = asked.held;
        }
    }

    fn stores(&self, name: &str, i: usize, asked: &mut Asked) -> bool {
        let Some(d) = self.sized(name) else {
            return false;
        };
        let x = &d.params()[i];
        let is_type = match &d {
            Declared::Snapshot(_) => (snaps::owner(name))
                .and_then(|owner| self.core_params(owner))
                .is_some_and(|(types, _)| types.iter().any(|p| !p.r#const && p.name == *x)),
            Declared::Logical(d) => !d.consts.contains_key(x),
        };
        let question = (name.to_string(), i);
        if asked.held.contains(&question) {
            return true;
        }
        if !is_type || !asked.seen.insert(question.clone()) {
            return false;
        }
        let found = (d.fields().iter().flatten()).any(|s| self.holds_value(s, x, asked));
        if found {
            asked.held.insert(question);
        }
        found
    }

    fn holds_value(&self, s: &ShapeTree, x: &str, asked: &mut Asked) -> bool {
        match s {
            ShapeTree::Proof { .. } => false,
            ShapeTree::Record { fields, .. } => {
                (fields.iter()).any(|(_, s)| self.holds_value(s, x, asked))
            }
            ShapeTree::Scalar { r#type } => match &**r#type {
                TmTree::Var { x: y } => x == y,
                TmTree::ShapeTy { s } => self.holds_value(s, x, asked),
                t => match (pair_at(t), type_at(t)) {
                    (Some(pair), _) => [pair.first, pair.second].into_iter().any(|t| {
                        let of = ShapeTree::Scalar {
                            r#type: Arc::new(t.clone()),
                        };
                        self.holds_value(&of, x, asked)
                    }),
                    (None, Some((name, args))) => self.argument_held(name, &args, x, asked),
                    (None, None) => false,
                },
            },
            ShapeTree::Named { name, args } => {
                let args: Vec<&TmTree> = args.iter().collect();
                self.argument_held(&snaps::type_name(name), &args, x, asked)
            }
        }
    }

    fn argument_held(&self, name: &str, args: &[&TmTree], x: &str, asked: &mut Asked) -> bool {
        (args.iter().enumerate()).any(|(i, a)| {
            let of = ShapeTree::Scalar {
                r#type: Arc::new((*a).clone()),
            };
            a.any_var(&|y| x == y) && self.holds_value(&of, x, asked) && self.stores(name, i, asked)
        })
    }

    /// The size of `x`, of the shape `s`, over the size functions of the
    /// type parameters it names; none for 0.
    fn size_of_shape(&self, s: &ShapeTree, x: TmTree) -> Option<TmTree> {
        match s {
            ShapeTree::Proof { .. } => None,
            ShapeTree::Scalar { r#type } => self.size_of(r#type, x),
            ShapeTree::Record { fields, .. } => {
                let names: Vec<String> = fields.iter().map(|(f, _)| f.clone()).collect();
                sum(self.sizes_of_fields(&fields_of(fields), &|i| field(&x, &names[i])))
            }
            ShapeTree::Named { name, args } => {
                self.size_at(&snaps::type_name(name), &args.iter().collect::<Vec<_>>(), x)
            }
        }
    }

    /// The sizes of fields with the shapes `shapes`, where `at` reads each.
    fn sizes_of_fields(
        &self,
        shapes: &[ShapeTree],
        at: &dyn Fn(usize) -> TmTree,
    ) -> Vec<Option<TmTree>> {
        (shapes.iter().enumerate())
            .map(|(i, s)| {
                let size = self.size_of_shape(s, t_::var(FIELD))?;
                // the fields before it are bound in its type
                let size = map_free(&size, 0, &|j, d| match i.checked_sub(1 + j as usize) {
                    Some(before) => shift(&at(before), d),
                    None => TmTree::Bound {
                        i: j - i as u32 + d,
                    },
                });
                Some(subst_under(&size, &[(FIELD.into(), at(i))]))
            })
            .collect()
    }

    fn size_of(&self, t: &TmTree, x: TmTree) -> Option<TmTree> {
        match t {
            TmTree::Var { x: p } => Some(t_::app(t_::var(&function_var(p)), x)),
            TmTree::ShapeTy { s } => self.size_of_shape(s, x),
            t => {
                let Some(pair) = pair_at(t) else {
                    let (name, args) = type_at(t)?;
                    return self.size_at(name, &args, x);
                };
                let first = pair.part("PSigma.fst", &x);
                let second = self.size_of(
                    &instantiate(pair.second, &first),
                    pair.part("PSigma.snd", &x),
                );
                sum(vec![self.size_of(pair.first, first), second])
            }
        }
    }

    fn size_at(&self, name: &str, args: &[&TmTree], x: TmTree) -> Option<TmTree> {
        let stored = self.size_functions(name)?;
        let functions = (args.iter().zip(stored)).filter(|(_, stored)| *stored);
        let functions = functions.map(|(t, _)| self.size_function(t));
        let args: Vec<TmTree> = args.iter().map(|t| (*t).clone()).collect();
        let by = t_::at_levels(&by_name(name), self.size_levels(name, &args));
        let all: Vec<TmTree> = args.into_iter().chain(functions).chain([x]).collect();
        Some(t_::apps(by, all))
    }

    /// The size of the values of the type `t`, as a function.
    fn size_function(&self, t: &TmTree) -> TmTree {
        let of = self.size_of(&shift(t, 1), TmTree::Bound { i: 0 });
        applied(t.clone(), of.unwrap_or_else(|| t_::nat(0)))
    }

    /// The kernel's name of the constructor `i` of its type `name`.
    pub(in super::super) fn size_constructor(&self, name: &str, i: usize) -> Option<String> {
        self.sized(name)?.constructor(name, i)
    }

    /// What the equation for a value of the type `name` at `args` and the
    /// size functions `functions` says, and its proof.
    pub(in super::super) fn size_equation(
        &self,
        name: &str,
        args: &[TmTree],
        functions: &[TmTree],
        of: Of<'_>,
    ) -> Option<(TmTree, TmTree)> {
        let d = self.sized(name)?;
        let shapes = d.fields();
        let levels = self.size_levels(name, args);
        let head = |c: &str| {
            let all = args.iter().chain(functions).cloned();
            t_::apps(t_::at_levels(c, levels.clone()), all)
        };
        let (parts, whole, values, proof) = match of {
            Of::Struct(x, names) => {
                let at = |i: usize| field(&value(0), &names[i]);
                let parts = self.sizes_of_fields(&shapes[0], &at);
                let proof = t_::app(head(&equation_name(name)), x.clone());
                (parts, x.clone(), vec![x], proof)
            }
            Of::Made { ctor, made, fields } => {
                let parts = self.sizes_of_fields(&shapes[ctor], &value);
                let ctor = d.constructor(name, ctor)?;
                let proof = t_::apps(head(&equation_name(&ctor)), fields.clone());
                (parts, made, fields, proof)
            }
        };
        let one = t_::nat(1);
        let sum = match sum(parts) {
            Some(rest) => t_::apps(t_::c("Nat.add", &[]), [one, rest]),
            None => one,
        };
        let stored = self.size_functions(name)?;
        let stored = (d.params().iter().zip(stored)).filter(|(_, stored)| *stored);
        let of_params = stored.map(|(x, _)| function_var(x)).zip(functions.to_vec());
        let sub: Vec<(String, TmTree)> = (d.params().iter().cloned().zip(args.iter().cloned()))
            .chain(of_params)
            .chain((values.into_iter().enumerate()).map(|(i, v)| (value_var(i), v)))
            .collect();
        let size = t_::app(head(&by_name(name)), whole);
        let mut sum = subst_under(&sum, &sub);
        // a size in it takes the levels of what the parameters stand for
        self.field_levels(&mut sum, &[]);
        Some((proof, t_::eq(t_::c("Nat", &[]), size, sum)))
    }
}

fn value(i: usize) -> TmTree {
    t_::var(&value_var(i))
}

fn field(t: &TmTree, f: &str) -> TmTree {
    TmTree::Field {
        t: Arc::new(t.clone()),
        f: f.to_string(),
    }
}

fn fields_of(fields: &[(String, ShapeTree)]) -> Vec<ShapeTree> {
    fields.iter().map(|(_, s)| s.clone()).collect()
}

/// A type's name and arguments.
fn type_at(t: &TmTree) -> Option<(&str, Vec<&TmTree>)> {
    let (name, _, args) = trees::spine(t)?;
    Some((name, args))
}

/// The type of the pairs of a `first` and a `second`, which is over the
/// first. The snapshot of an array is one: its list, and a proof of its
/// length.
struct Pair<'a> {
    /// The arguments and universes that `PSigma` and what reads a pair take.
    args: Vec<&'a TmTree>,
    levels: Vec<Level>,
    first: &'a TmTree,
    second: &'a TmTree,
}

impl Pair<'_> {
    /// What `get` reads of the pair `x`.
    fn part(&self, get: &str, x: &TmTree) -> TmTree {
        let args = self.args.iter().map(|a| (*a).clone());
        t_::apps(
            t_::at_levels(get, self.levels.clone()),
            args.chain([x.clone()]),
        )
    }
}

fn pair_at(t: &TmTree) -> Option<Pair<'_>> {
    let (name, levels, args) = trees::spine(t)?;
    let ("PSigma", &[first, TmTree::Lam { body, .. }]) = (name, &args[..]) else {
        return None;
    };
    Some(Pair {
        first,
        second: body,
        levels: levels.to_vec(),
        args,
    })
}

/// The sum of the sizes that are not 0.
fn sum(parts: Vec<Option<TmTree>>) -> Option<TmTree> {
    let all = parts.into_iter().flatten().rev();
    all.reduce(|rest, p| t_::apps(t_::c("Nat.add", &[]), [p, rest]))
}

/// The function of a value of the type `t` that `body` is, which is `f`
/// where that is `f x`.
pub(in super::super) fn applied(t: TmTree, body: TmTree) -> TmTree {
    if let TmTree::App { f, a } = &body
        && matches!(**a, TmTree::Bound { i: 0 })
        && let Some(f) = unshift(f, 1)
    {
        return f;
    }
    t_::lam(t, body)
}
