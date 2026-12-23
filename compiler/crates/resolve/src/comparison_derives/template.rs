//! Built-in derive templates. The resolver supplies the selected trait
//! and bound paths. No lookup or string parsing happens in these templates.
use proverb_syntax::{
    Kind as K, Node,
    expansion::{Input, Tokens},
    quote,
};

pub(super) struct Declaration<'a> {
    decl: Node<'a>,
    text: &'a Input<'a>,
    params: Vec<Node<'a>>,
}

impl<'a> Declaration<'a> {
    pub(super) fn new(decl: Node<'a>, text: &'a Input<'a>) -> Self {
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

    pub(super) fn expand(
        &self,
        relation: &str,
        path: &Tokens,
        receiver: &Tokens,
        bound: &Tokens,
    ) -> Tokens {
        let Self { decl, text, params } = self;
        let decl = *decl;
        let generics = generic_list(params, text, Some(bound));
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

fn generic_list(params: &[Node<'_>], text: &Input<'_>, bound: Option<&Tokens>) -> Tokens {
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

fn compare(decl: Node<'_>, text: &Input<'_>, runtime_trait: Option<&Tokens>) -> Tokens {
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
            let count = v
                .child(K::TupleType)
                .map_or(0, |t| t.children().filter(|c| !c.is_token()).count());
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
            let same = and((0..count).map(|i| {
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
    and(decl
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

fn and(parts: impl Iterator<Item = Tokens>) -> Tokens {
    let terms = join(parts, quote!("&&"));
    if terms.is_empty() {
        quote!("true")
    } else {
        terms
    }
}
