//! Construct the snapshot of the zero representation, including each
//! proof in declaration order. A proof cannot appeal to its own result.
use super::{Declaration, K, Tokens, join, quote};
use proverb_syntax::Span;

type Proofs = Vec<(Tokens, Span, String)>;

impl Declaration<'_> {
    pub(in crate::comparison_derives) fn zero_impl(
        &self,
        prefix: &str,
        receiver: &Tokens,
        l: &Tokens,
        m: &Tokens,
        g: &Tokens,
    ) -> (Tokens, Proofs) {
        let name = Tokens::capture(self.decl.child(K::Ident).unwrap(), self.text);
        let (generics, constraints) = self.byte_head();
        let class = quote!([m]"::Zeroable");
        let is_enum = self.decl.kind() == K::EnumItem;
        let (constructor, list) = if is_enum {
            let Some((variant, _)) = self.explicit_tags().into_iter().find(|(_, tag)| *tag == 0)
            else {
                // The declaration checker diagnoses a missing zero tag.
                return (Tokens::default(), vec![]);
            };
            let Some(id) = variant.child(K::Ident) else {
                return (Tokens::default(), vec![]);
            };
            (
                quote!([name]"::"[Tokens::capture(id, self.text)]),
                variant.child(K::TupleType),
            )
        } else {
            (
                name,
                self.decl
                    .child(K::FieldList)
                    .or_else(|| self.decl.child(K::TupleFieldList)),
            )
        };
        let named = list.is_some_and(|l| l.kind() == K::FieldList);
        let mut proofs = vec![];
        let mut bindings = Tokens::default();
        let mut openings = Vec::new();
        let mut fields = Vec::new();
        for f in list
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|n| !n.is_token())
        {
            let t = if is_enum {
                f
            } else {
                let Some(t) = f.children().find(|n| n.kind().is_type_node()) else {
                    continue;
                };
                t
            };
            let ty = Tokens::capture(t, self.text);
            let key = f.child(K::Ident).filter(|_| named);
            let label = key
                .map(|k| quote!([Tokens::capture(k,self.text)]":"))
                .unwrap_or_default();
            if let Some(k) = key
                && let Some(proof) = f.proof_annotation()
                && let Some(prop) = proof.children().find(|n| !n.is_token())
            {
                // Keep a proof in its own definition, so that opening zero
                // never has to re-run a hole and errors name the field.
                let method = Tokens::ident(format!("{prefix}Zero{}", proofs.len()));
                let field = Tokens::capture(k, self.text);
                let p = Tokens::capture(prop, self.text);
                let check = if openings.is_empty() {
                    quote!("prove!(_) by |g: "[g]"| g.check()")
                } else {
                    let names = join(
                        openings.iter().map(|(_, t): &(_, Tokens)| quote!([t])),
                        quote!(","),
                    );
                    quote!("prove!(_) by |g: "[g]"| g.open(names!("[names]")).check()")
                };
                let body = quote!("impl"[generics][receiver][constraints]"{
                    logic fn "[method]"() -> @({"[bindings][p]"}) {"[check]"}
                }");
                let proven = quote!([receiver]"::"[method]"()");
                proofs.push((body, proof.span(), k.text(self.text).to_string()));
                fields.push(quote!([label][proven]));
                bindings.splice(&quote!("let "[field]" = "[proven]";"));
                continue;
            }
            let zero = quote!("<"[ty]" as "[class]">::zero");
            fields.push(quote!([label][zero]"()"));
            if let Some(k) = key {
                let field = Tokens::capture(k, self.text);
                let proj = match t.text(self.text) {
                    "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => quote!(".as_nat()"),
                    "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => quote!(".as_int()"),
                    _ => Tokens::default(),
                };
                bindings.splice(&quote!("let "[field]" = "[zero]"()"[proj]";"));
                if !proj.is_empty() && !openings.iter().any(|(n, _)| *n == t.text(self.text)) {
                    openings.push((t.text(self.text), zero));
                }
            }
        }
        let args = join(fields.into_iter(), quote!(","));
        let body = if named {
            quote!([constructor]"{"[args]"}")
        } else if list.is_some() {
            quote!([constructor]"("[args]")")
        } else {
            quote!([constructor])
        };
        let item = quote!("impl"[generics][class]"for"[receiver][constraints]"{
            logic fn zero() -> "[l]"::Snap<Self> {"[body]"}
        }");
        (item, proofs)
    }
}
