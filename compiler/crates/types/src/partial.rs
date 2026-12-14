//! Closed representation choices for standard Partible implementations.
//! This checks the declaration independently of the code generator. Even an
//! accepted pair still needs checked code for open, finish and projection.
use crate::ty::{Std, Store};
use crate::{AdtKind, Kind, Reader, Sigs, Ty, items, typed_out};

// The closed structural default of partial.partible. Only the standard
// trait has this rule, including when reached through a type alias.
// A type parameter stays abstract. Derivation fixes the companion
// at the declaration. Preserve all actual arguments when projecting
// it. Checking the impl still validates the representation separately.
pub(super) fn projection(reader: &Reader<'_>, store: &mut impl Store, ty: Ty) -> Ty {
    let Kind::Associated(interface, member, parts) = store.kind(ty) else {
        return ty;
    };
    if !reader.std().is_lang(interface, "partible") || store.len(parts) != 1 {
        return ty;
    }
    let Some(slot) = reader.std().lang_item("slot") else {
        return ty;
    };
    let t = store.at(parts, 0);
    match store.kind(t) {
        Kind::Array(elem, n) => {
            let args = store.mk_list(&[elem]);
            let p = store.mk(Kind::Associated(interface, member, args));
            let elem = projection(reader, store, p);
            store.mk(Kind::Array(elem, n))
        }
        Kind::Tuple(fields) => {
            let mut output = vec![];
            for i in 0..store.len(fields) {
                let field = store.at(fields, i);
                let args = store.mk_list(&[field]);
                let p = store.mk(Kind::Associated(interface, member, args));
                output.push(projection(reader, store, p));
            }
            let args = store.mk_list(&output);
            store.mk(Kind::Tuple(args))
        }
        Kind::Adt(id, args) if items::partible_product(reader, id) => {
            let whole = reader.item(id);
            let module = reader.resolved().world.module(whole.module);
            let Some([companion]) = module
                .names
                .get(&format!("Partial{}", whole.name))
                .map(Vec::as_slice)
            else {
                return ty;
            };
            if reader.item(*companion).file != whole.file {
                return ty;
            }
            store.mk(Kind::Adt(*companion, args))
        }
        Kind::Int(_)
        | Kind::Float(_)
        | Kind::Char
        | Kind::Bool
        | Kind::Adt(..)
        | Kind::FnPtr(..)
        | Kind::Std(Std::Ptr, _) => store.mk(Kind::Adt(slot, parts)),
        _ => ty,
    }
}

pub(super) fn representation(reader: &Reader<'_>, sigs: &Sigs, partial: Ty, whole: Ty) -> bool {
    // A cycle through an alias can get here before the ordinary layout
    // diagnostic. Keep the same structural depth bound as the generator.
    paired(reader, sigs, partial, whole, 0)
}

fn paired(reader: &Reader<'_>, sigs: &Sigs, partial: Ty, whole: Ty, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    let i = &sigs.interner;
    match (i.global_kind(partial), i.global_kind(whole)) {
        (Kind::Array(a, Some(n)), Kind::Array(b, Some(m))) => {
            n == m && paired(reader, sigs, a, b, depth + 1)
        }
        (Kind::Tuple(xs), Kind::Tuple(ys)) => {
            let (xs, ys) = (i.global_list(xs), i.global_list(ys));
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(&x, &y)| paired(reader, sigs, x, y, depth + 1))
        }
        (Kind::Adt(a, ap), Kind::Adt(b, bp)) if items::partible_product(reader, b) => {
            let (Some(x), Some(y)) = (sigs.adts.get(&a), sigs.adts.get(&b)) else {
                return false;
            };
            // Only a companion generated in the declaring file has this
            // identity. Resolution rejects duplicates. Designation of the
            // whole type, by itself, never authorizes a lookalike.
            x.file == y.file
                && x.name == format!("Partial{}", y.name)
                && i.global_list(ap) == i.global_list(bp)
                && x.generics.len() == y.generics.len()
                && i.global_list(ap).len() == x.generics.len()
                && [x, y].iter().all(|s| {
                    s.kind == AdtKind::Struct
                        && !s.tuple
                        && !s.logical
                        && !s.not_discard
                        && !typed_out::implements_drop(sigs, s.item)
                })
                && x.fields.len() == y.fields.len()
                && x.fields.iter().zip(&y.fields).all(|(f, g)| {
                    f.name == g.name
                        && f.vis == g.vis
                        && !f.logical
                        && !g.logical
                        && !f.proof
                        && !g.proof
                        && paired(reader, sigs, f.ty, g.ty, depth + 1)
                })
        }
        (_, Kind::Array(..) | Kind::Tuple(..)) => false,
        (Kind::Adt(slot, args), _) => {
            reader.std().is_lang(slot, "slot") && i.global_list(args) == [whole]
        }
        _ => false,
    }
}
