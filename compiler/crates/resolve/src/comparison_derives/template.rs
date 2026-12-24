//! Built-in derive templates. The resolver supplies the selected trait
//! and bound paths. No lookup or string parsing happens in these templates.
use proverb_syntax::{Kind as K, Node, expansion::Tokens, quote};

pub(super) struct Declaration<'a> {
    decl: Node<'a>,
    text: &'a str,
    params: Vec<Node<'a>>,
}

impl<'a> Declaration<'a> {
    pub(super) fn new(decl: Node<'a>, text: &'a str) -> Self {
        let params = decl
            .child(K::Generics)
            .into_iter()
            .flat_map(|g| g.children())
            .filter(|p| p.kind() == K::GenericParam)
            .collect();
        Self { decl, text, params }
    }

    pub(super) fn generic(&self) -> bool {
        !self.params.is_empty()
    }

    pub(super) fn receiver(&self) -> Tokens {
        let name = Tokens::capture(self.decl.child(K::Ident).unwrap(), self.text);
        quote!([name][generic_list(&self.params, self.text, None)])
    }

    /// The implementation of `path`, the trait `DecidableEq`, for `receiver`:
    /// the type itself, or its model by the alias `model_of`
    /// (`gen.derive.decidable-eq`).
    pub(super) fn decidable_eq(
        &self,
        path: &Tokens,
        receiver: &Tokens,
        model_of: Option<&Tokens>,
    ) -> Tokens {
        let Self { decl, text, params } = self;
        let mut compared = vec![];
        for field in fields(*decl) {
            idents(field, text, &mut compared);
        }
        let is_compared = |p: Node<'_>| {
            p.child(K::Ident)
                .is_some_and(|n| compared.contains(&n.text(text)))
        };
        // `T: DecidableEq` for a logical type, which makes `T` logical, and
        // `ModelOf<T>: DecidableEq` for a model
        let bounded = |p| (model_of.is_none() && is_compared(p)).then_some(path);
        let mut bounds = Tokens::default();
        if let Some(model_of) = model_of {
            for p in params.iter().filter(|p| is_compared(**p)) {
                let name = Tokens::capture(p.child(K::Ident).unwrap(), text);
                bounds.splice(&quote!([model_of] "<" [name] ">:" [path] ","));
            }
        }
        let constraints = match decl.child(K::WhereClause) {
            Some(written) => {
                let comma = written
                    .children()
                    .last()
                    .is_some_and(|c| c.text(text) == ",");
                let sep = if comma {
                    Tokens::default()
                } else {
                    quote!(",")
                };
                quote!([Tokens::capture(written, text)][sep][bounds])
            }
            None if bounds.is_empty() => bounds,
            None => quote!("where"[bounds]),
        };
        // Elaboration reads from `same` how each field is compared, and
        // writes both members itself (`elab::from_typed::derived`): a
        // proof from this body takes every pair of variants.
        let body = decided(*decl, text);
        quote!(
            "impl" [generic_list(params, text, Some(&bounded))] [path] "for" [receiver] [constraints] "{"
            "logic fn same(a: Self, b: Self) -> bool {" [body] "}"
            "logic fn decides(a: Self, b: Self)"
            "-> @(<Self as" [path] ">::same(a, b) === true <==> a === b) { _ }"
            "}"
        )
    }

    /// The implementation of the trait at `path`, the language item
    /// `relation`, for `receiver`. `laws` names how the law proofs read
    /// the relation and the parts' own laws (`gen.std.logical.laws`).
    pub(super) fn expand(
        &self,
        relation: &str,
        path: &Tokens,
        receiver: &Tokens,
        bound: &Tokens,
        laws: &Laws<'_>,
    ) -> Tokens {
        let Self { decl, text, params } = self;
        let decl = *decl;
        let generics = generic_list(params, text, Some(&|_| Some(bound)));
        let constraints = decl
            .child(K::WhereClause)
            .map(|n| Tokens::capture(n, text))
            .unwrap_or_default();
        let method = match relation {
            "cmp.partial_eq" => {
                let body = compare(decl, text, Some(path));
                quote!("fn eq(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) {" [body] "}")
            }
            "logic.partial_equiv" => {
                let body = compare(decl, text, None);
                let symm = law(decl, text, laws, path, Law::Symm);
                let trans = law(decl, text, laws, path, Law::Trans);
                quote!(
                    "logic fn equiv(a: Self, b: Self) -> Prop {" [body] "}"
                    "logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) {" [symm] "}"
                    "logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c) {" [trans] "}"
                )
            }
            "logic.equiv" => {
                let refl = law(decl, text, laws, path, Law::Refl);
                quote!("logic fn refl(a: Self) -> @(a == a) {" [refl] "}")
            }
            "logic.exact_equiv" => {
                let exact = law(decl, text, laws, path, Law::Exact);
                quote!("logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b) {" [exact] "}")
            }
            _ => Tokens::default(),
        };
        quote!("impl" [generics] [path] "for" [receiver] [constraints] "{" [method] "}")
    }
}

/// The compared fields' types, those of an enum's variants together: not
/// the proofs.
fn fields<'a>(decl: Node<'a>) -> impl Iterator<Item = Node<'a>> {
    let variants = decl
        .child(K::VariantList)
        .into_iter()
        .flat_map(|l| l.children())
        .filter_map(|v| v.child(K::TupleType))
        .flat_map(|t| t.children().filter(|c| !c.is_token()));
    let own = decl
        .children()
        .filter(|n| matches!(n.kind(), K::FieldList | K::TupleFieldList))
        .flat_map(|l| l.children())
        .filter(|f| matches!(f.kind(), K::Field | K::TupleField))
        .filter(|f| f.child(K::ProofType).is_none());
    variants.filter(|c| c.kind() != K::ProofType).chain(own)
}

/// Every name in `n`.
fn idents<'a>(n: Node<'a>, text: &'a str, out: &mut Vec<&'a str>) {
    if n.kind() == K::Ident {
        out.push(n.text(text));
    }
    for c in n.children() {
        idents(c, text, out);
    }
}

/// How a derived law proof names what it uses: the `PartialEquiv` trait,
/// whose `equiv` it opens, and for a model's relation the `ModelOf` alias,
/// at which each part's own law is read.
pub(super) struct Laws<'a> {
    pub(super) partial_equiv: &'a Tokens,
    pub(super) model_of: Option<&'a Tokens>,
}

/// A relation a law assumes, `x == y`, and its proof's name.
type Assumed = (&'static str, &'static str, &'static str);

#[derive(Clone, Copy)]
enum Law {
    Refl,
    Symm,
    Trans,
    /// `ExactEquiv::exact`: `a == b` makes `a === b`
    Exact,
}

impl Law {
    /// The values the law relates, in order.
    fn sides(self) -> &'static [&'static str] {
        match self {
            Law::Refl => &["a"],
            Law::Symm | Law::Exact => &["a", "b"],
            Law::Trans => &["a", "b", "c"],
        }
    }

    /// The relations the law assumes, each with its proof, then the one it
    /// proves: for `exact`, none, since it proves `===`.
    fn relations(self) -> (&'static [Assumed], Option<(&'static str, &'static str)>) {
        match self {
            Law::Refl => (&[], Some(("a", "a"))),
            Law::Symm => (&[("a", "b", "h")], Some(("b", "a"))),
            Law::Trans => (&[("a", "b", "h1"), ("b", "c", "h2")], Some(("a", "c"))),
            Law::Exact => (&[("a", "b", "h")], None),
        }
    }

    /// The proposition the law proves.
    fn goal(self) -> Tokens {
        match self.relations().1 {
            Some((x, y)) => {
                let (x, y) = (Tokens::ident(x), Tokens::ident(y));
                quote!([x] "==" [y])
            }
            None => quote!("a === b"),
        }
    }

    /// The part's own law at the parts `xs`, one from each side.
    fn of_part(self, ty: &Tokens, path: &Tokens, xs: &[Tokens]) -> Tokens {
        let mut args = Tokens::default();
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                args.splice(&quote!(","));
            }
            args.splice(x);
        }
        match self {
            Law::Refl => quote!("<" [ty] "as" [path] ">::refl(" [args] ")"),
            Law::Symm => quote!("<" [ty] "as" [path] ">::symm(" [args] ", _)"),
            Law::Trans => quote!("<" [ty] "as" [path] ">::trans(" [args] ", _, _)"),
            Law::Exact => quote!("<" [ty] "as" [path] ">::exact(" [args] ", _)"),
        }
    }
}

/// What `x == y` says of the parts:
/// `unfold!(<Self as PartialEquiv>::equiv(x, y))`.
fn unfolded(laws: &Laws<'_>, x: &str, y: &str) -> Tokens {
    let (x, y) = (Tokens::ident(x), Tokens::ident(y));
    let pe = laws.partial_equiv;
    quote!("unfold!(<Self as" [pe] ">::equiv(" [x] "," [y] "))")
}

/// An assumed relation, opened: `let _h: @(unfold!(..)) = h;`
fn open(laws: &Laws<'_>, (x, y, h): Assumed) -> Tokens {
    let (opened, h) = (Tokens::ident(format!("_{h}")), Tokens::ident(h));
    quote!("let" [opened] ": @(" [unfolded(laws, x, y)] ") =" [h] ";")
}

/// The type at which a part's law is read: the part's own type, or for a
/// model's relation, its model.
fn part_type(laws: &Laws<'_>, ty: Tokens) -> Tokens {
    match laws.model_of {
        Some(m) => quote!([m] "<" [ty] ">"),
        None => ty,
    }
}

/// A law's proof by the parts' own laws (`gen.std.logical.laws`): for a
/// struct, the relation opened on each side and each field's law; for an
/// enum, a `match` on each value in turn, the relation opened in each arm
/// with the same variant on every side and each payload's law there, and
/// in an arm with another variant, the assumed relation opened to `false`.
fn law(decl: Node<'_>, text: &str, laws: &Laws<'_>, path: &Tokens, l: Law) -> Tokens {
    // `PartialEquiv`'s own laws are read through its path; `Equiv`'s
    // `refl` through `Equiv`'s
    let (assumed, proved) = l.relations();
    let opened = || {
        let mut out = Tokens::default();
        for a in assumed {
            out.splice(&open(laws, *a));
        }
        out
    };
    // the law from its parts' laws, all in scope
    let close = match proved {
        Some((x, y)) => quote!("prove!(" [unfolded(laws, x, y)] ")"),
        None => quote!("_"),
    };
    if let Some(variants) = decl.child(K::VariantList) {
        let name = Tokens::capture(decl.child(K::Ident).unwrap(), text);
        let variants: Vec<_> = variants
            .children()
            .filter(|n| n.kind() == K::Variant)
            .filter_map(|v| {
                let tag = Tokens::capture(v.child(K::Ident)?, text);
                let types: Vec<Tokens> = v
                    .child(K::TupleType)
                    .map(|t| {
                        t.children()
                            .filter(|c| !c.is_token())
                            .map(|c| part_type(laws, Tokens::capture(c, text)))
                            .collect()
                    })
                    .unwrap_or_default();
                Some((tag, types))
            })
            .collect();
        let several = variants.len() > 1;
        let pattern = |tag: &Tokens, n: usize, side: &str| {
            let mut pat = quote!([name] "::" [tag]);
            if n != 0 {
                let args = join(
                    (0..n).map(|i| Tokens::ident(format!("{side}{i}"))),
                    quote!(","),
                );
                pat.splice(&quote!("(" [args] ")"));
            }
            pat
        };
        let sides = l.sides();
        let goal = l.goal();
        let mut body = Tokens::default();
        for (tag, types) in &variants {
            // the same variant on every side: each payload's law
            let mut same = opened();
            same.splice(&prefixes(assumed, types.len(), |x, i| {
                Tokens::ident(format!("{x}{i}"))
            }));
            for (i, ty) in types.iter().enumerate() {
                let xs: Vec<Tokens> = sides
                    .iter()
                    .map(|s| Tokens::ident(format!("{s}{i}")))
                    .collect();
                let e = Tokens::ident(format!("_e{i}"));
                same.splice(&quote!("let" [e] "=" [l.of_part(ty, path, &xs)] ";"));
            }
            same.splice(&close);
            let mut arm = quote!("{" [same] "}");
            // inward from the last side: a `match` on each side after the
            // first, its other variants refuted by the relation before it
            for (k, side) in sides.iter().enumerate().skip(1).rev() {
                let mut other = Tokens::default();
                if several {
                    // the opened relation is a `false` the search refutes
                    other.splice(&open(laws, assumed[k - 1]));
                    other.splice(&quote!("let g: @(" [goal] ") = unreachable(_); g"));
                    other = quote!("_ => {" [other] "},");
                }
                let side_t = Tokens::ident(*side);
                arm = quote!("match" [side_t] "{" [pattern(tag, types.len(), side)] "=>" [arm] "," [other] "}");
            }
            body.splice(&quote!([pattern(tag, types.len(), sides[0])] "=>" [arm] ","));
        }
        return quote!("match a {" [body] "}");
    }
    let name = Tokens::capture(decl.child(K::Ident).unwrap(), text);
    let all: Vec<Node<'_>> = decl
        .children()
        .filter(|n| matches!(n.kind(), K::FieldList | K::TupleFieldList))
        .flat_map(|l| l.children())
        .filter(|f| matches!(f.kind(), K::Field | K::TupleField))
        .collect();
    let tuple = decl.child(K::TupleFieldList).is_some();
    let key = |i: usize, f: Node<'_>| {
        f.child(K::Ident)
            .map_or_else(|| Tokens::index(i), |n| Tokens::capture(n, text))
    };
    // the compared fields: each field but a proof
    let fields: Vec<(Tokens, Tokens)> = all
        .iter()
        .enumerate()
        .filter(|(_, f)| f.child(K::ProofType).is_none())
        .filter_map(|(i, f)| {
            let ty = f.children().find(|c| c.kind().is_type_node())?;
            Some((key(i, *f), part_type(laws, Tokens::capture(ty, text))))
        })
        .collect();
    // `exact` matches each side on its one constructor, since `===` of two
    // structs is read through constructions, and a struct value is not one
    // until it is matched; the other laws read the fields
    let bound = matches!(l, Law::Exact);
    let part = |x: &str, i: usize| {
        if bound {
            Tokens::ident(format!("{x}{i}"))
        } else {
            let (x, key) = (Tokens::ident(x), &fields[i].0);
            quote!([x] "." [key])
        }
    };
    let mut out = opened();
    out.splice(&prefixes(assumed, fields.len(), part));
    for (i, (_, ty)) in fields.iter().enumerate() {
        let xs: Vec<Tokens> = l.sides().iter().map(|s| part(s, i)).collect();
        let e = Tokens::ident(format!("_e{i}"));
        out.splice(&quote!("let" [e] "=" [l.of_part(ty, path, &xs)] ";"));
    }
    out.splice(&close);
    if !bound {
        return out;
    }
    let pattern = |side: &str| {
        let mut compared = 0;
        let parts = join(
            all.iter().enumerate().map(|(i, f)| {
                let value = if f.child(K::ProofType).is_some() {
                    quote!("_")
                } else {
                    compared += 1;
                    Tokens::ident(format!("{side}{}", compared - 1))
                };
                if tuple {
                    value
                } else {
                    quote!([key(i, *f)] ":" [value])
                }
            }),
            quote!(","),
        );
        match (all.is_empty(), tuple) {
            (true, _) => quote!([name]),
            (false, true) => quote!([name] "(" [parts] ")"),
            (false, false) => quote!([name] "{" [parts] "}"),
        }
    };
    for side in l.sides().iter().rev() {
        let side_t = Tokens::ident(*side);
        out = quote!("match" [side_t] "{" [pattern(side)] "=> {" [out] "}," "}");
    }
    out
}

/// `<A: X, B>` with each parameter's own bounds and what `bound` adds, or
/// for `None` the names alone.
fn generic_list<'a, 'b>(
    params: &[Node<'a>],
    text: &str,
    bound: Option<&dyn Fn(Node<'a>) -> Option<&'b Tokens>>,
) -> Tokens {
    if params.is_empty() {
        return Tokens::default();
    }
    let mut out = quote!("<");
    for (i, p) in params.iter().enumerate() {
        if i > 0 {
            out.splice(&quote!(","));
        }
        if let Some(bound) = bound {
            for c in p.children().take_while(|c| c.kind() != K::Eq) {
                out.splice(&Tokens::capture(c, text));
            }
            let Some(bound) = bound(*p) else {
                continue;
            };
            let sep = if p.child(K::Bounds).is_some() {
                quote!("+")
            } else {
                quote!(":")
            };
            out.splice(&quote!([sep][bound]));
        } else if let Some(n) = p.child(K::Ident) {
            out.splice(&Tokens::capture(n, text));
        }
    }
    quote!([out] ">")
}

fn compare(decl: Node<'_>, text: &str, runtime_trait: Option<&Tokens>) -> Tokens {
    // Use the resolved derive path even if the type has an inherent eq.
    let comparison = |left: Tokens, right: Tokens| match runtime_trait {
        Some(path) => quote!([path] "::eq(&" [left] ", &" [right] ")"),
        None => quote!([left] "==" [right]),
    };
    let (a, b, borrow) = if runtime_trait.is_some() {
        (quote!("self"), quote!("other"), quote!("&"))
    } else {
        (quote!("a"), quote!("b"), Tokens::default())
    };
    fieldwise(decl, text, (a, b, borrow), &comparison, &|same| same)
}

/// Two values of one variant with the same fields, decided.
fn decided(decl: Node<'_>, text: &str) -> Tokens {
    let values = (quote!("a"), quote!("b"), Tokens::default());
    let comparison = |left: Tokens, right: Tokens| quote!([left] "===" [right]);
    fieldwise(
        decl,
        text,
        values,
        &comparison,
        &|same| quote!("decide!(" [same] ")"),
    )
}

/// `a` and `b` have one variant, and each two of their compared fields are
/// the same by `comparison`; `whole` is about all the fields of a variant.
fn fieldwise(
    decl: Node<'_>,
    text: &str,
    (a, b, borrow): (Tokens, Tokens, Tokens),
    comparison: &dyn Fn(Tokens, Tokens) -> Tokens,
    whole: &dyn Fn(Tokens) -> Tokens,
) -> Tokens {
    let all = |parts: &mut dyn Iterator<Item = Tokens>| {
        let terms = join(parts, quote!("&&"));
        if terms.is_empty() {
            quote!("true")
        } else {
            whole(terms)
        }
    };
    if let Some(variants) = decl.child(K::VariantList) {
        let name = Tokens::capture(decl.child(K::Ident).unwrap(), text);
        let variants: Vec<_> = variants
            .children()
            .filter(|n| n.kind() == K::Variant)
            .collect();
        let mut arms = Tokens::default();
        for v in &variants {
            let Some(tag) = v.child(K::Ident) else {
                continue;
            };
            let tag = Tokens::capture(tag, text);
            let proofs: Vec<bool> = v
                .child(K::TupleType)
                .into_iter()
                .flat_map(|t| t.children().filter(|c| !c.is_token()))
                .map(|c| c.kind() == K::ProofType)
                .collect();
            let count = proofs.len();
            let pattern = |side: &str| {
                let mut pat = quote!([name] "::" [tag]);
                if count != 0 {
                    let args = join(
                        (0..count).map(|i| Tokens::ident(format!("{side}{i}"))),
                        quote!(","),
                    );
                    pat.splice(&quote!("(" [args] ")"));
                }
                pat
            };
            let same = all(&mut (0..count).filter(|i| !proofs[*i]).map(|i| {
                comparison(
                    Tokens::ident(format!("a{i}")),
                    Tokens::ident(format!("b{i}")),
                )
            }));
            let other = if variants.len() > 1 {
                quote!(", _ => false")
            } else {
                Tokens::default()
            };
            arms.splice(&quote!([pattern("a")] "=> match" [borrow] [b] "{" [pattern("b")] "=>" [same] [other] "},"));
        }
        return quote!("match" [borrow] [a] "{" [arms] "}");
    }
    all(&mut decl
        .children()
        .filter(|n| matches!(n.kind(), K::FieldList | K::TupleFieldList))
        .flat_map(|l| l.children())
        .filter(|f| matches!(f.kind(), K::Field | K::TupleField))
        .enumerate()
        .filter(|(_, f)| f.child(K::ProofType).is_none())
        .map(|(i, f)| {
            let key = f
                .child(K::Ident)
                .map_or_else(|| Tokens::index(i), |n| Tokens::capture(n, text));
            comparison(quote!([a] "." [key]), quote!([b] "." [key]))
        }))
}

/// The search reads the parts of a fact a few conjunctions deep: a longer
/// chain, the assumed relation opened to the `n` parts' comparisons, is
/// read through named prefixes of it, each a part of the one before.
/// `part(x, i)` is part `i` of side `x`.
fn prefixes(
    assumed: &[(&str, &str, &str)],
    n: usize,
    part: impl Fn(&str, usize) -> Tokens,
) -> Tokens {
    let mut out = Tokens::default();
    for (x, y, _) in assumed {
        let mut k = n.saturating_sub(3);
        while k >= 2 {
            let terms = join(
                (0..k).map(|i| quote!([part(x, i)] "==" [part(y, i)])),
                quote!("&&"),
            );
            let name = Tokens::ident(format!("_{x}{y}{k}"));
            out.splice(&quote!("let" [name] ": @(" [terms] ") = _;"));
            k = k.saturating_sub(3);
        }
    }
    out
}

fn join(parts: impl Iterator<Item = Tokens>, sep: Tokens) -> Tokens {
    let mut out = Tokens::default();
    for part in parts {
        if !out.is_empty() {
            out.splice(&sep);
        }
        out.splice(&part);
    }
    out
}
