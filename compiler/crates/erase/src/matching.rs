//! Whether a program that a session changed step by step is the one a clean
//! build gives. The numbers of functions, data and types may differ, since a
//! session keeps the ones it has given out.
use crate::ir::*;
use std::collections::{HashMap, HashSet};

type Matches = std::result::Result<(), String>;

struct Pairs<'a> {
    live: &'a Program,
    clean: &'a Program,
    /// The clean number of each live one.
    functions: HashMap<usize, usize>,
    statics: HashMap<usize, usize>,
    types: HashMap<TypeId, TypeId>,
    taken: HashSet<TypeId>,
    todo: Vec<(TypeId, TypeId)>,
    /// The type of each struct and of each enum, in both programs.
    aggregates: [HashMap<Type, TypeId>; 2],
}

fn aggregates(p: &Program) -> HashMap<Type, TypeId> {
    let types = p.types.iter().cloned().enumerate();
    types
        .filter(|(_, t)| matches!(t, Type::Struct(_) | Type::Enum(_)))
        .map(|(i, t)| (t, TypeId(i)))
        .collect()
}

impl Pairs<'_> {
    /// Pair two types and give the live one its clean number. What the
    /// types contain is compared later, since a type can contain itself.
    fn ty(&mut self, live: &mut TypeId, clean: TypeId) -> bool {
        let same = match self.types.get(live) {
            Some(known) => *known == clean,
            None => {
                self.types.insert(*live, clean);
                self.todo.push((*live, clean));
                self.taken.insert(clean)
            }
        };
        *live = clean;
        same
    }

    fn aggregate(&mut self, live: Type, clean: Type) -> bool {
        let [a, b] = &self.aggregates;
        match (a.get(&live).copied(), b.get(&clean)) {
            (Some(mut live), Some(&clean)) => self.ty(&mut live, clean),
            _ => false,
        }
    }

    fn types(&mut self) -> Matches {
        while let Some((live, clean)) = self.todo.pop() {
            let mut t = self.live.types[live.0].clone();
            let other = &self.clean.types[clean.0];
            let same = match (&mut t, other) {
                (Type::Pointer(a), Type::Pointer(b))
                | (Type::Array(a, _), Type::Array(b, _))
                | (Type::Slice(a), Type::Slice(b)) => self.ty(a, *b),
                (Type::FnPtr(ps, r), Type::FnPtr(qs, s)) => {
                    ps.iter_mut().zip(qs).all(|(p, q)| self.ty(&mut p.1, q.1)) && self.ty(r, *s)
                }
                (Type::Struct(a), Type::Struct(b)) => {
                    let mut d = self.live.structs[*a].clone();
                    let other = &self.clean.structs[*b];
                    *a = *b;
                    let mut fields = d.fields.iter_mut().zip(&other.fields);
                    fields.all(|(f, g)| self.ty(&mut f.ty, g.ty)) && d == *other
                }
                (Type::Enum(a), Type::Enum(b)) => {
                    let mut d = self.live.enums[*a].clone();
                    let other = &self.clean.enums[*b];
                    *a = *b;
                    let mut variants = d.variants.iter_mut().zip(&other.variants);
                    variants.all(|(v, w)| {
                        let mut fields = v.fields.iter_mut().zip(&w.fields);
                        fields.all(|(f, g)| self.ty(f, *g))
                    }) && d == *other
                }
                _ => true,
            };
            if !same || t != *other {
                return Err(format!("type {} is {t:?}, not {other:?}", live.0));
            }
        }
        Ok(())
    }

    fn reference(
        &mut self,
        live: GlobalRef<&mut usize, &mut TypeId>,
        clean: &GlobalRef<usize, TypeId>,
    ) -> bool {
        match (live, clean) {
            (GlobalRef::Function(i), GlobalRef::Function(j))
            | (GlobalRef::ForeignFn(i), GlobalRef::ForeignFn(j)) => {
                let same = self.functions.get(i) == Some(j);
                *i = *j;
                same
            }
            (GlobalRef::Static(i), GlobalRef::Static(j)) => {
                let same = self.statics.get(i) == Some(j);
                *i = *j;
                same
            }
            (GlobalRef::Struct(i), GlobalRef::Struct(j)) => {
                self.aggregate(Type::Struct(std::mem::replace(i, *j)), Type::Struct(*j))
            }
            (GlobalRef::Enum(i), GlobalRef::Enum(j)) => {
                self.aggregate(Type::Enum(std::mem::replace(i, *j)), Type::Enum(*j))
            }
            (GlobalRef::Type(t), GlobalRef::Type(u)) => self.ty(t, *u),
            _ => false,
        }
    }

    fn function(&mut self, live: usize, clean: usize) -> bool {
        let mut f = self.live.functions[live].clone();
        let other = &self.clean.functions[clean];
        let mut locals = f.locals.iter_mut().zip(&other.locals);
        let mut same =
            self.ty(&mut f.result, other.result) && locals.all(|(l, m)| self.ty(&mut l.ty, m.ty));
        for (s, t) in f.statements.iter_mut().zip(&other.statements) {
            let mut references = vec![];
            let Ok(()) = t.try_for_each_global(|r| {
                references.push(match r {
                    GlobalRef::Function(i) => GlobalRef::Function(*i),
                    GlobalRef::ForeignFn(i) => GlobalRef::ForeignFn(*i),
                    GlobalRef::Static(i) => GlobalRef::Static(*i),
                    GlobalRef::Struct(i) => GlobalRef::Struct(*i),
                    GlobalRef::Enum(i) => GlobalRef::Enum(*i),
                    GlobalRef::Type(t) => GlobalRef::Type(*t),
                });
                Ok::<_, std::convert::Infallible>(())
            });
            let mut references = references.iter();
            let Ok(()) = s.try_for_each_global_mut(|r| {
                same &= references.next().is_some_and(|c| self.reference(r, c));
                Ok::<_, std::convert::Infallible>(())
            });
        }
        same && f == *other
    }

    fn data(&mut self, live: usize, clean: usize) -> bool {
        let mut item = self.live.statics[live].clone();
        let other = &self.clean.statics[clean];
        let mut same = self.ty(&mut item.ty, other.ty);
        for (word, wanted) in item.init.iter_mut().zip(&other.init) {
            same &= match (word, wanted) {
                (Operand::Function(i), Operand::Function(j)) => {
                    let paired = self.functions.get(i) == Some(j);
                    *i = *j;
                    paired || uncalled(&self.clean.functions[*j])
                }
                (Operand::Address(i), Operand::Address(j)) => {
                    // A table that nothing reads yet points to itself.
                    let paired = self.statics.get(i) == Some(j) || *j == clean;
                    *i = *j;
                    paired
                }
                (Operand::SizeOf(t), Operand::SizeOf(u))
                | (Operand::OffsetOf(t, _), Operand::OffsetOf(u, _))
                | (Operand::AlignOf(t), Operand::AlignOf(u)) => self.ty(t, *u),
                (Operand::SpareOf(t, a), Operand::SpareOf(u, b)) => a == b && self.ty(t, *u),
                (Operand::EnumOf(t, a), Operand::EnumOf(u, b)) => a == b && self.ty(t, *u),
                _ => true,
            };
        }
        same && item == *other
    }
}

/// Whether this entry of a member table is one that nothing calls. A session
/// can still have the member there that an older revision called.
fn uncalled(f: &Function) -> bool {
    f.name.ends_with("<uncalled>")
}

impl Program {
    /// Compare a session's program with the clean one. What only an older
    /// revision needed can still be in it, but it publishes nothing.
    pub fn matches(&self, clean: &Program) -> Matches {
        fn pair(
            what: &str,
            live: impl Iterator<Item = (usize, [u8; 32])>,
            clean: impl Iterator<Item = (usize, [u8; 32], bool)>,
            name: impl Fn(usize) -> String,
        ) -> std::result::Result<HashMap<usize, usize>, String> {
            let mut symbols = HashMap::new();
            for (i, symbol) in live {
                if symbols.insert(symbol, i).is_some() {
                    return Err(format!("two {what}s of one symbol: {i}"));
                }
            }
            let mut pairs = HashMap::new();
            for (i, symbol, optional) in clean {
                if let Some(at) = symbols.get(&symbol) {
                    pairs.insert(*at, i);
                } else if !optional {
                    return Err(format!("no {what} {}", name(i)));
                }
            }
            Ok(pairs)
        }
        if self.target != clean.target {
            return Err("another target".into());
        }
        let vacant = |f: &Function| f.name.is_empty();
        let functions = pair(
            "function",
            (0..self.functions.len())
                .filter(|&i| !vacant(&self.functions[i]))
                .map(|i| (i, self.function_symbol(i))),
            (0..clean.functions.len()).map(|i| {
                let optional = uncalled(&clean.functions[i]);
                (i, clean.function_symbol(i), optional)
            }),
            |i| clean.functions[i].name.clone(),
        )?;
        let statics = pair(
            "static",
            (0..self.statics.len())
                .filter(|&i| !self.statics[i].name.is_empty())
                .map(|i| (i, self.data_symbol(i))),
            (0..clean.statics.len()).map(|i| (i, clean.data_symbol(i), false)),
            |i| clean.statics[i].name.clone(),
        )?;
        for (i, f) in self.functions.iter().enumerate() {
            // A call through a pointer to foreign code is no symbol.
            let publishes = !f.linkage.is_internal() && f.linkage != Linkage::Through;
            if publishes && !functions.contains_key(&i) {
                return Err(format!("{} is published", f.name));
            }
        }
        let mut pairs = Pairs {
            live: self,
            clean,
            functions,
            statics,
            types: HashMap::new(),
            taken: HashSet::new(),
            todo: vec![],
            aggregates: [aggregates(self), aggregates(clean)],
        };
        for (live, clean) in pairs.functions.clone() {
            if !pairs.function(live, clean) {
                let name = &self.functions[live].name;
                return Err(format!("another body of {name}"));
            }
        }
        for (live, clean) in pairs.statics.clone() {
            if !pairs.data(live, clean) {
                let name = &self.statics[live].name;
                return Err(format!("another value of {name}"));
            }
        }
        if self.type_exports.len() != clean.type_exports.len() {
            return Err("other type exports".into());
        }
        for ((name, live), (wanted, clean)) in self.type_exports.iter().zip(&clean.type_exports) {
            let same = match (live, clean) {
                (Some(live), Some(clean)) => pairs.ty(&mut { *live }, *clean),
                (live, clean) => live == clean,
            };
            if name != wanted || !same {
                return Err(format!("another type export {name}"));
            }
        }
        pairs.types()
    }
}
