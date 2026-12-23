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

    pub(super) fn expand(
        &self,
        relation: &str,
        path: &Tokens,
        receiver: &Tokens,
        bound: &Tokens,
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
                quote!("logic fn equiv(a: Self, b: Self) -> Prop {" [body] "}")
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
