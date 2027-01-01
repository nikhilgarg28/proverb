//! The declaration checks behind the compiler's byte and zero derives
//! (bytes.class.derive). Check authority to construct every field before
//! looking at storage: a zero-sized private token still needs the class.
use crate::{
    AdtKind, AdtSig, FastMap, Kind, Reader, Sigs, Ty, codes, items::last_segment, repr_bytes, show,
};
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Class {
    Into,
    Try,
    From,
    Zero,
}

impl Class {
    pub(super) fn of(r: &Reader<'_>, id: ItemId) -> Option<Self> {
        [
            ("bytes.into", Self::Into),
            ("bytes.try", Self::Try),
            ("bytes.from", Self::From),
            ("bytes.zero", Self::Zero),
        ]
        .into_iter()
        .find_map(|(key, class)| r.is_lang(id, key).then_some(class))
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Into => "IntoBytes",
            Self::Try => "TryFromBytes",
            Self::From => "FromBytes",
            Self::Zero => "Zeroable",
        }
    }

    fn implies(self, wanted: Self) -> bool {
        self == wanted || (self == Self::From && wanted == Self::Try)
    }
}

fn derives<'a>(r: &Reader<'a>, a: &AdtSig) -> (FileId, Vec<(Class, Node<'a>)>) {
    let (file, node) = r.unrecorded().world.attributed(a.item);
    let classes = r
        .node(file, node)
        .child(K::Bounds)
        .into_iter()
        .flat_map(|bs| bs.children())
        .filter(|b| b.kind() == K::Bound)
        .filter_map(|b| {
            let token = last_segment(b.child(K::PathType)?)?;
            let Def::Item(id) = r.def(file, token.index())? else {
                return None;
            };
            Some((Class::of(r, id)?, b))
        })
        .collect();
    (file, classes)
}

fn has(r: &Reader<'_>, sigs: &Sigs, a: &AdtSig, t: Ty, c: Class) -> bool {
    let types = &sigs.interner;
    match types.global_kind(t) {
        Kind::Int(_) | Kind::Float(_) => true,
        Kind::Str | Kind::Slice(_) if c == Class::Zero => false,
        Kind::Adt(id, args) if c == Class::Zero && r.is_lang(id, "option") => {
            matches!(types.global_list(args), [inner] if matches!(types.global_kind(*inner),
                Kind::Std(crate::ty::Std::Ptr, _) | Kind::FnPtr(..)))
        }
        Kind::Bool | Kind::Char | Kind::Str => c != Class::From,
        Kind::Tuple(xs) => types.global_list(xs).is_empty(),
        Kind::Array(elem, _) | Kind::Slice(elem) => has(r, sigs, a, elem, c),
        Kind::Param(_) | Kind::Associated(..) => a
            .bounds
            .iter()
            .any(|b| b.receiver == t && Class::of(r, b.interface).is_some_and(|k| k.implies(c))),
        Kind::Adt(id, _) => sigs
            .adts
            .get(&id)
            .is_some_and(|part| derives(r, part).1.iter().any(|(k, _)| k.implies(c))),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Part {
    Data { size: u128, align: u32 },
    Count(u64),
    Unknown,
}

impl Part {
    fn count(self) -> Option<u64> {
        match self {
            Self::Count(n) => Some(n),
            _ => None,
        }
    }
}

type Shapes = FastMap<(ItemId, Vec<Part>), Part>;

/// Only called on fields already required to have IntoBytes. Hence their
/// size is just the amount of data, including the tag of a fieldless enum.
/// Do not use a logical layout size of zero on overflow to infer no padding.
fn part(sigs: &Sigs, t: Ty, args: &[Part], cache: &mut Shapes, depth: usize) -> Part {
    use Part::{Count, Data, Unknown};
    if depth == 0 {
        return Unknown;
    }
    let types = &sigs.interner;
    let scalar = sigs.target.scalar_align;
    let integer = |i: crate::IntTy| {
        let bits = i.bits(sigs.target);
        Data {
            size: u128::from(bits / 8),
            align: scalar.int(bits),
        }
    };
    match types.global_kind(t) {
        Kind::Param(i) => args.get(i as usize).copied().unwrap_or(Unknown),
        Kind::Numeral(n) => Count(n),
        Kind::Int(i) => integer(i),
        Kind::Float(bits) => Data {
            size: u128::from(bits / 8),
            align: scalar.float(bits.into()),
        },
        Kind::Bool => Data { size: 1, align: 1 },
        Kind::Char => Data { size: 4, align: 4 },
        Kind::Tuple(xs) if types.global_list(xs).is_empty() => Data { size: 0, align: 1 },
        Kind::Array(elem, n) => {
            let Data { size, align } = part(sigs, elem, args, cache, depth - 1) else {
                return Unknown;
            };
            let Count(n) = part(sigs, n, args, cache, depth - 1) else {
                return Unknown;
            };
            match size.checked_mul(n.into()) {
                Some(0) => Data { size: 0, align: 1 },
                Some(size) => Data { size, align },
                None => Unknown,
            }
        }
        Kind::Adt(id, params) => {
            let Some(a) = sigs.adts.get(&id) else {
                return Unknown;
            };
            if let Some(i) = a.tag {
                return integer(i);
            }
            let actual = types
                .global_list(params)
                .iter()
                .map(|&p| part(sigs, p, args, cache, depth - 1))
                .collect::<Vec<_>>();
            let key = (id, actual);
            if let Some(&cached) = cache.get(&key) {
                return cached;
            }
            cache.insert(key.clone(), Unknown);
            let value = record(sigs, a, &key.1, cache, depth - 1).unwrap_or(Unknown);
            cache.insert(key, value);
            value
        }
        _ => Unknown,
    }
}

/// Test each boundary before adding the next field, and the final stride.
/// An empty field has alignment one and does not change the boundary.
fn record(
    sigs: &Sigs,
    a: &AdtSig,
    args: &[Part],
    cache: &mut Shapes,
    depth: usize,
) -> Result<Part, String> {
    let mut align = match a.align {
        None => 1,
        Some(t) => part(sigs, t, args, cache, depth)
            .count()
            .and_then(proverb_target::alignment)
            .ok_or("the alignment is unknown")? as u32,
    };
    let mut size = 0u128;
    let mut previous = None;
    let boundary = |n: u128, k: u32, name: Option<&str>| -> Result<(), String> {
        let padding = n.wrapping_neg() % u128::from(k);
        if padding != 0 {
            let field = name.unwrap_or("the first field");
            let (unit, verb) = if padding == 1 {
                ("byte", "belongs")
            } else {
                ("bytes", "belong")
            };
            return Err(format!(
                "{padding} {unit} after `{field}` {verb} to no field"
            ));
        }
        Ok(())
    };
    for field in a.fields.iter().filter(|f| !f.logical) {
        let Part::Data { size: n, align: k } = part(sigs, field.ty, args, cache, depth) else {
            return Err(format!("the layout of `{}` is unknown", field.name));
        };
        if n == 0 {
            continue;
        }
        boundary(size, k, previous)?;
        size = size
            .checked_add(n)
            .ok_or("the size of the fields is too large")?;
        align = align.max(k);
        previous = Some(field.name.as_str());
    }
    boundary(size, align, previous)?;
    Ok(Part::Data {
        size,
        align: if size == 0 { 1 } else { align },
    })
}

fn padding(sigs: &Sigs, a: &AdtSig) -> Result<(), String> {
    let types = &sigs.interner;
    let open = a.align.is_some_and(|t| types.mentions_parameter(t))
        || a.fields
            .iter()
            .any(|f| !f.logical && types.mentions_parameter(f.ty));
    if !open {
        if a.fields
            .iter()
            .any(|f| matches!(types.global_kind(f.ty), Kind::Str | Kind::Slice(_)))
        {
            return Ok(());
        }
        record(sigs, a, &[], &mut Shapes::default(), 64)?;
        return Ok(());
    }
    let mut seen = FastMap::default();
    let mut last = None;
    for f in a
        .fields
        .iter()
        .filter(|f| !f.logical && repr_bytes(sigs, f.ty, &mut seen))
    {
        if let Some((prev, ty)) = last
            && ty != f.ty
        {
            return Err(format!(
                "there may be bytes between `{prev}` and `{}`",
                f.name
            ));
        }
        last = Some((&f.name, f.ty));
    }
    if a.align.is_some() {
        if let Some((name, _)) = last {
            return Err(format!("there may be bytes after `{name}`"));
        }
        return Err("the alignment may add bytes".into());
    }
    Ok(())
}

fn validate(
    r: &Reader<'_>,
    sigs: &Sigs,
    a: &AdtSig,
    c: Class,
    checks: &[Option<Span>],
) -> Result<(), String> {
    if a.kind == AdtKind::Union {
        return Err("a union has a logical tag".into());
    }
    if a.logical || a.phantom {
        return Err(format!("`{}` is logical or `Phantom`", a.name));
    }
    if a.not_discard {
        return Err(format!("`{}` is `!Discard`", a.name));
    }
    if sigs.drop_impl(a.item).is_some() {
        return Err(format!("`{}` implements `Drop`", a.name));
    }
    if c != Class::Zero && a.fixed_repr.is_none() && !a.foreign && a.tag.is_none() {
        let mut seen = FastMap::default();
        if a.align.is_none()
            || a.fields
                .iter()
                .filter(|f| !f.logical && repr_bytes(sigs, f.ty, &mut seen))
                .take(2)
                .count()
                > 1
        {
            return Err(format!("`{}` has no fixed layout", a.name));
        }
    }
    let require = |ty| {
        if has(r, sigs, a, ty, c) {
            return Ok(());
        }
        let name = show(r, sigs, &a.generics, ty);
        Err(format!("`{name}` is not known to be `{}`", c.name()))
    };
    if a.kind == AdtKind::Enum {
        if c == Class::From {
            return Err("an enum requires a valid tag".into());
        }
        let variants = if c == Class::Zero {
            if a.tag.is_none() {
                return Err("the enum needs an integer representation".into());
            }
            let Some(i) = a.tag_values.iter().position(|&t| t == 0) else {
                return Err("the enum has no variant with tag 0".into());
            };
            &a.variants[i..=i]
        } else {
            &a.variants[..]
        };
        for v in variants {
            if c == Class::Into && !v.payload.is_empty() {
                return Err(format!("`{}` has a payload", v.name));
            }
            for &t in &v.payload {
                if matches!(sigs.interner.global_kind(t), Kind::Proof) {
                    return Err(format!("`{}` carries a proof", v.name));
                }
                require(t)?;
            }
        }
        return Ok(());
    }
    for (i, f) in a.fields.iter().enumerate() {
        if f.proof {
            if c == Class::From {
                return Err(format!("`{}` is a proof", f.name));
            }
            if c == Class::Try && checks.get(i).copied().flatten().is_none() {
                return Err(format!("`{}` has no `#[check(..)]`", f.name));
            }
        } else if f.logical {
            return Err(format!("`{}` is a logical field", f.name));
        } else {
            require(f.ty).map_err(|why| format!("field `{}`: {why}", f.name))?;
        }
    }
    if c == Class::Into {
        padding(sigs, a)?;
    }
    Ok(())
}

pub(super) fn check(r: &Reader<'_>, sigs: &Sigs, a: &AdtSig, out: &mut Vec<(FileId, Diagnostic)>) {
    let decl = r.node(a.file, r.item(a.item).node);
    if !a.fields.iter().any(|f| f.proof)
        && decl.child(K::Bounds).is_none()
        && r.unrecorded().world.spec_declarations.is_empty()
    {
        return;
    }
    let (fi, classes) = derives(r, a);
    let checks: Vec<_> = decl
        .child(K::FieldList)
        .into_iter()
        .flat_map(|n| n.children())
        .filter(|f| f.kind() == K::Field)
        .map(|field| {
            field
                .children()
                .filter(|n| n.kind() == K::Attr)
                .find(|n| n.child(K::FieldCheck).is_some())
                .map(|n| n.span())
        })
        .collect();
    if !classes.iter().any(|(c, _)| *c == Class::Try) {
        for &at in checks.iter().flatten() {
            out.push((
                a.file,
                Diagnostic::new(
                    codes::BYTE_DERIVE,
                    "a field test needs `TryFromBytes`",
                    at,
                    "this type does not derive `TryFromBytes`",
                )
                .help("derive `TryFromBytes` on the struct, or remove this test"),
            ));
        }
    }
    for (class, bound) in classes {
        let reason = if bound.child(K::Bang).is_some() || bound.child(K::Question).is_some() {
            "write the class without `!` or `?`".into()
        } else if let Err(why) = validate(r, sigs, a, class, &checks) {
            why
        } else {
            continue;
        };
        let name = class.name();
        let help = match class {
            Class::Zero => {
                "use fields with a zero value and an integer tag of 0 for the zero variant"
            }
            Class::From => "use `TryFromBytes` if only some byte sequences are values",
            Class::Try => {
                "use a fixed layout, provide a test for each proof, and require every other field to be `TryFromBytes`"
            }
            Class::Into => {
                "use a fixed layout with no padding and require every field to be `IntoBytes`"
            }
        };
        out.push((
            fi,
            Diagnostic::new(
                codes::BYTE_DERIVE,
                format!("cannot derive `{name}` for `{}`", a.name),
                bound.span(),
                reason,
            )
            .help(help),
        ));
    }
}
