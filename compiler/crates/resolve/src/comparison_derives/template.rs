//! Built-in derive templates. The resolver supplies the selected trait
//! and bound paths. No lookup or string parsing happens in these templates.
mod reader;
mod tagged;
mod zero;
pub(super) use reader::Reader;

use proverb_syntax::{
    Kind as K, Node,
    expansion::{Input, Tokens},
    quote,
};

use super::STRUCTURAL;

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
            .filter(|p| matches!(p.kind(), K::GenericParam | K::ConstParam))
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

    /// Byte classes use exactly the bounds of the declaration. A missing
    /// bound must fail at the derive, never narrow the generated impl.
    fn byte_head(&self) -> (Tokens, Tokens) {
        let generics = generic_list(&self.params, self.text, Some(&|_| None));
        let constraints = self
            .decl
            .child(K::WhereClause)
            .map(|n| Tokens::capture(n, self.text))
            .unwrap_or_default();
        (generics, constraints)
    }

    fn uniform_field(&self) -> Option<Node<'a>> {
        let mut types =
            fields(self.decl).filter_map(|f| f.children().find(|n| n.kind().is_type_node()));
        let first = types.next()?;
        types
            .all(|t| t.text(self.text) == first.text(self.text))
            .then_some(first)
    }

    pub(super) fn joins_fields(&self) -> bool {
        self.decl.kind() != K::EnumItem && fields(self.decl).nth(1).is_some()
    }

    /// Writer and reader bounds can be passed separately. Use the same
    /// relation in their supertrait, even under a generic parameter.
    pub(super) fn byte_representation(
        &self,
        receiver: &Tokens,
        l: &Tokens,
        m: &Tokens,
        writes: bool,
    ) -> Tokens {
        let (generics, constraints) = self.byte_head();
        let body = if writes {
            quote!([m]"::fits<Self>("[l]"::len(b)) && b === <Self as "[m]"::IntoBytes>::bytes(x)")
        } else {
            quote!("<Self as "[m]"::TryFromBytes>::reads(b,x)")
        };
        quote!("impl"[generics][m]"::ByteRepresentation for "[receiver][constraints]"{
            logic fn represents(b:"[l]"::List<"[l]"::Snap<u8>>,x:"[l]"::Snap<Self>) -> Prop {"[body]"}
        }")
    }

    pub(super) fn byte_class(
        &self,
        key: &str,
        path: &Tokens,
        receiver: &Tokens,
        logical: &Tokens,
        mem: &Tokens,
        goal: &Tokens,
    ) -> Tokens {
        let (generics, constraints) = self.byte_head();
        let value_size = quote!([mem]"::value_size");
        let members = if key == "bytes.into" {
            let writer = if self.decl.kind() == K::EnumItem {
                self.tag_bytes(path, logical)
            } else {
                self.field_bytes(path, logical, &value_size)
            };
            let proof = self.writer_length(path, receiver, logical, mem, goal);
            let relation = quote!("<"[receiver]" as "[mem]"::ByteRepresentation>::represents");
            let bytes = quote!("<Self as "[path]">::bytes(x)");
            let represents = quote!("<Self as "[mem]"::ByteRepresentation>::represents");
            let open = quote!("prove!(_) by |g:"[goal]"| g.open(names!("[relation]")).check()");
            quote!("logic fn bytes(x: "[logical]"::Snap<Self>) -> "[logical]"::List<"[logical]"::Snap<u8>> {"[writer]"}
                    logic fn bytes_count(x: "[logical]"::Snap<Self>) -> @("[logical]"::len(<Self as "[path]">::bytes(x)) === "[value_size]"<Self>(x)) {"[proof]"}
                logic fn encode(x:"[logical]"::Snap<Self>, _f:@("[mem]"::fits<Self>("[logical]"::len("[bytes]")))) -> @("[represents]"("[bytes]",x)) {
                    "[open]"
                }
                logic fn representation_bytes(b:"[logical]"::List<"[logical]"::Snap<u8>>,x:"[logical]"::Snap<Self>,r:@("[represents]"(b,x))) ->
                    @(b === "[bytes]" && "[mem]"::fits<Self>("[logical]"::len(b))) {
                    let expand = prove!("[relation]"(b,x) ==> unfold!("[relation]"(b,x))) by |g:"[goal]"| g.open(names!("[relation]")).check();
                    let _facts = expand(r);
                    _
                }")
        } else {
            Tokens::default()
        };
        quote!("impl"[generics][path]"for"[receiver][constraints]"{"[members]"}")
    }

    /// Open only the writer under construction. Each field's interface
    /// proves the length of the part it contributes. The concatenations
    /// follow the same right-associated order as field_bytes.
    fn writer_length(
        &self,
        path: &Tokens,
        receiver: &Tokens,
        l: &Tokens,
        m: &Tokens,
        goal: &Tokens,
    ) -> Tokens {
        let close = quote!("prove!(_) by |g: "[goal]"| g.open(names!(<"[receiver]" as "[path]">::bytes)).check()");
        if self.decl.kind() == K::EnumItem {
            let Some((tag, _)) = proverb_syntax::declared_tag(self.decl, self.text) else {
                return close;
            };
            let ty = Tokens::capture(tag, self.text);
            let name = Tokens::capture(self.decl.child(K::Ident).unwrap(), self.text);
            let mut arms = Tokens::default();
            for (variant, next) in self.explicit_tags() {
                let Some(id) = variant.child(K::Ident) else {
                    continue;
                };
                let case = Tokens::capture(id, self.text);
                let magnitude = Tokens::integer(next.unsigned_abs());
                let value = if next < 0 {
                    quote!("-"[magnitude])
                } else {
                    magnitude
                };
                arms.splice(&quote!([name]"::"[case]"=> {let _tag = <"[ty]" as "[path]">::bytes_count("[value]");"[close]"},"));
            }
            return quote!("match x {"[arms]"}");
        }
        let mut facts = Tokens::default();
        let mut acc = Tokens::default();
        let parts: Vec<_> = fields(self.decl).enumerate().collect();
        for &(i, f) in parts.iter().rev() {
            let Some(t) = f.children().find(|n| n.kind().is_type_node()) else {
                continue;
            };
            let ty = Tokens::capture(t, self.text);
            let name = f
                .child(K::Ident)
                .map_or_else(|| Tokens::index(i), |n| Tokens::capture(n, self.text));
            let len = Tokens::ident(format!("_field{i}"));
            let width = Tokens::ident(format!("_combined{i}"));
            let bytes = quote!("<"[ty]" as "[path]">::bytes(x."[name]")");
            facts.splice(&quote!("let "[len]" = <"[ty]" as "[path]">::bytes_count(x."[name]");"));
            if acc.is_empty() {
                acc = bytes;
            } else {
                facts.splice(&quote!("let "[width]" = "[l]"::len_append("[bytes]","[acc]");"));
                acc = quote!([l]"::append("[bytes]","[acc]")");
            }
        }
        if !self.joins_fields() {
            return quote!([facts][close]);
        }
        if self.generic()
            && let Some(t) = self.uniform_field()
        {
            let n = Tokens::integer(parts.len() as u128);
            let ty = Tokens::capture(t, self.text);
            // The fields may each fit when the aggregate does not. In
            // that case its writer is empty. Reduce the branch in the
            // writer with the proof of the test, and use the product
            // equation only in the nonempty branch.
            let size = quote!([m]"::value_size<"[receiver]">(x)");
            let bytes = quote!("<"[receiver]" as "[path]">::bytes(x)");
            let reduce = quote!("|q: bool| "[bytes]" === if q {"[l]"::List::Nil} else {"[acc]"}");
            let finish = quote!("prove!(_) by |g:"[goal]"| g.substitute().check()");
            return quote!(
                "let expanded = prove!("[bytes]" === unfold!("[bytes]"));
                if decide!("[size]" === 0) {
                    let zero: @(decide!("[size]" === 0) === true) = _;
                    let _bytes: @("[bytes]" === "[l]"::List::Nil) =
                        "[l]"::subst(zero, "[reduce]", expanded);
                    let _empty = "[l]"::len_nil<"[l]"::Snap<u8>>();
                    "[finish]"
                } else {
                    let positive: @(decide!("[size]" === 0) === false) = _;
                    let _bytes: @("[bytes]" === "[acc]") =
                        "[l]"::subst(positive, "[reduce]", expanded);
                    "[facts]"
                    let _product = "[m]"::nonempty_array<"[ty]","[n]">(_);
                    let _total: @("[l]"::len("[acc]") === "[size]") = _;
                    "[finish]"
                }"
            );
        }
        // First account for the appended lists, then reduce the
        // writer's zero-size branch. Substitution must see the inner
        // append before the outer one can have a known size.
        if !self.generic() {
            facts.splice(&quote!(
                "let _total: @("[l]"::len("[acc]") === "[m]"::value_size<"[receiver]">(x)) =
                    prove!(_) by |g:"[goal]"| g.substitute().check();"
            ));
        }
        quote!("if decide!("[m]"::value_size<"[receiver]">(x) === 0) {"[close]"} else {"[facts][close]"}")
    }

    /// A successful derive proves that these parts cover the whole
    /// representation. In particular there is no tail padding to invent.
    fn field_bytes(&self, path: &Tokens, logical: &Tokens, value_size: &Tokens) -> Tokens {
        let mut parts = fields(self.decl)
            .enumerate()
            .filter_map(|(i, field)| {
                let ty = Tokens::capture(
                    field.children().find(|n| n.kind().is_type_node())?,
                    self.text,
                );
                let name = field
                    .child(K::Ident)
                    .map_or_else(|| Tokens::index(i), |n| Tokens::capture(n, self.text));
                Some(quote!("<"[ty]"as"[path]">::bytes(x."[name]")"))
            })
            .peekable();
        let mut writer = Tokens::default();
        let mut joins = 0;
        while let Some(part) = parts.next() {
            if parts.peek().is_some() {
                writer.splice(&quote!([logical]"::append("[part]","));
                joins += 1;
            } else {
                writer.splice(&part);
            }
        }
        if joins == 0 {
            return if writer.is_empty() {
                quote!([logical]"::List::Nil")
            } else {
                writer
            };
        }
        for _ in 0..joins {
            writer.splice(&quote!(")"));
        }
        // An oversized instantiation has size zero even if its fields
        // would separately fit. A transparent tail can be unsized.
        quote!("if decide!("[value_size]"<Self>(x) === 0) { "[logical]"::List::Nil } else {"[writer]"}")
    }

    /// A fieldless enum writes its declared tag, including gaps and
    /// negative discriminants. Type checking diagnoses invalid tags.
    fn tag_bytes(&self, path: &Tokens, logical: &Tokens) -> Tokens {
        let Some((tag, _)) = proverb_syntax::declared_tag(self.decl, self.text) else {
            return quote!([logical]"::List::Nil");
        };
        if self.mixed() {
            return quote!([logical]"::List::Nil");
        }
        let ty = Tokens::capture(tag, self.text);
        let name = Tokens::capture(self.decl.child(K::Ident).unwrap(), self.text);
        let mut arms = Tokens::default();
        for (variant, next) in self.explicit_tags() {
            let Some(id) = variant.child(K::Ident) else {
                continue;
            };
            let case = Tokens::capture(id, self.text);
            let magnitude = Tokens::integer(next.unsigned_abs());
            let value = if next < 0 {
                quote!("-"[magnitude])
            } else {
                magnitude
            };
            arms.splice(&quote!([name]"::"[case]"=> <"[ty]"as"[path]">::bytes("[value]"),"));
        }
        quote!("match x {"[arms]"}")
    }

    /// Keep the reader and writer on the same numbering, including
    /// implicit successors after explicit negative or hexadecimal tags.
    fn explicit_tags(&self) -> Vec<(Node<'a>, i128)> {
        let mut next = 0i128;
        let mut tags = vec![];
        for variant in self
            .decl
            .child(K::VariantList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|n| n.kind() == K::Variant)
        {
            if let Some(n) = variant.child(K::Int) {
                let written = n.text(self.text).replace('_', "");
                let (value, _) = proverb_syntax::integer_parts(&written);
                let magnitude = value
                    .and_then(|v| i128::try_from(v).ok())
                    .unwrap_or_default();
                next = if variant.child(K::Minus).is_some() {
                    -magnitude
                } else {
                    magnitude
                };
            }
            tags.push((variant, next));
            next = next.saturating_add(1);
        }
        tags
    }

    /// A check is ordinary executable code. It can borrow earlier data
    /// fields, and assume exactly the preceding proofs. Checking the
    /// postcondition requires both implications, even for a constant test.
    pub(super) fn byte_checks(&self, prefix: &str) -> Vec<(Tokens, proverb_syntax::Span, String)> {
        let (generics, constraints) = self.byte_head();
        let mut previous: Vec<(Node<'a>, Node<'a>, bool)> = Vec::new();
        let mut checks = Vec::new();
        let ok = Tokens::ident(format!("{prefix}Ok"));
        for field in self
            .decl
            .child(K::FieldList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|f| f.kind() == K::Field)
        {
            let (Some(n), Some(t)) = (
                field.child(K::Ident),
                field.children().find(|n| n.kind().is_type_node()),
            ) else {
                continue;
            };
            if let Some(proof) = field.proof_annotation()
                && let Some(test) = field
                    .children()
                    .filter(|c| c.kind() == K::Attr)
                    .find_map(|a| a.child(K::FieldCheck))
                && let Some(expr) = test.children().find(|n| !n.is_token())
                && let Some(stmt) = proof.children().find(|n| !n.is_token())
            {
                // Tests borrow all preceding values. An earlier
                // test need not mention every one of them.
                let mut used = Vec::new();
                idents(expr, self.text, &mut used);
                idents(stmt, self.text, &mut used);
                for &(_, ty, _) in &previous {
                    idents(ty, self.text, &mut used);
                }
                let mut params = Tokens::default();
                for (i, &(name, ty, is_proof)) in previous.iter().enumerate() {
                    let arg = if used.contains(&name.text(self.text)) {
                        Tokens::capture(name, self.text)
                    } else {
                        Tokens::ident(format!("_{prefix}Unused{i}"))
                    };
                    let ty = Tokens::capture(ty, self.text);
                    let mode = if is_proof {
                        Tokens::default()
                    } else {
                        quote!("&")
                    };
                    params.splice(&quote!([arg]":"[mode][ty]","));
                }
                let method = Tokens::ident(format!("{prefix}Check{}", checks.len()));
                let body = Tokens::capture(expr, self.text);
                let p = Tokens::capture(stmt, self.text);
                // Module names have already been collected when derives
                // expand. An inherent method is available to the reader
                // through the same lookup as the generated valid_parts.
                let receiver = self.receiver();
                let item = quote!("impl"[generics][receiver][constraints]"{
                        fn "[method]"("[params]")->("[ok]":bool) gives(@("[ok]"<==>("[p]"))){"[body]"}
                    }");
                checks.push((item, test.span(), n.text(self.text).to_string()));
            }
            previous.push((n, t, field.proof_annotation().is_some()));
        }
        checks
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
                .is_some_and(|n| compared.contains(&n.text(*text)))
        };
        // `T: DecidableEq` for a logical type, which makes `T` logical, and
        // `ModelOf<T>: DecidableEq` for a model
        let bounded = |p| (model_of.is_none() && is_compared(p)).then_some(path);
        let mut bounds = Tokens::default();
        if let Some(model_of) = model_of {
            for p in params
                .iter()
                .filter(|p| p.kind() == K::GenericParam && is_compared(**p))
            {
                let name = Tokens::capture(p.child(K::Ident).unwrap(), text);
                bounds.splice(&quote!([model_of] "<" [name] ">:" [path] ","));
            }
        }
        let constraints = match decl.child(K::WhereClause) {
            Some(written) => {
                let comma = written
                    .children()
                    .last()
                    .is_some_and(|c| c.text(*text) == ",");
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

    /// The implementation of `path`, the trait `Drop`, which lets the fields
    /// go. `Needs`, `NeedsMut` and the bounds on parameters follow from the
    /// types of the fields, which are not known here: the type checker works
    /// them out (`values.drop.derive`).
    pub(super) fn drop(&self, path: &Tokens, receiver: &Tokens) -> Tokens {
        let Self { decl, text, params } = self;
        let constraints = decl
            .child(K::WhereClause)
            .map(|n| Tokens::capture(n, text))
            .unwrap_or_default();
        quote!(
            "impl" [generic_list(params, text, Some(&|_| None))] [path] "for" [receiver] [constraints] "{"
            "type Gives = ();"
            "fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) { }"
            "}"
        )
    }

    /// The implementation of `path`, the trait `Fungible`
    /// (`fn.contract.entries`). For `struct Page<n: Nat> { body: Entry, at: Nat, p: @(at === n) }`:
    ///
    /// ```text
    /// impl<n: Nat> Fungible for Page<n> {
    ///     fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) {
    ///         logic fn equal<n: Nat>(a: Snap<Page<n>>, b: Snap<Page<n>>, _h0: @(a.body === b.body)) -> @(a === b) {
    ///             match a { Page { body: _a0, at: _a1, p: _a2 } => match b { Page { body: _b0, at: _b1, p: _b2 } => _ } }
    ///         }
    ///         let _h0 = <Entry as Fungible>::same(&a.body, &b.body);
    ///         equal(snap!(a), snap!(b), _h0)
    ///     }
    /// }
    /// ```
    ///
    /// A field that a proof field gives a value, as `at` here, needs no
    /// `Fungible` type. Two values of an enum need not have one variant, so
    /// an enum with several fails this proof.
    pub(super) fn fungible(&self, path: &Tokens, receiver: &Tokens, equal: &Tokens) -> Tokens {
        let Self { decl, text, params } = self;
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
        let given = self.given(&all);
        let mut parts = Parts::default();
        let mut whole = vec![];
        let mut patterns = [vec![], vec![]];
        for (i, f) in all.iter().enumerate() {
            let named = |n: Node<'_>| given.contains(&n.text(*text));
            let fixed = f.child(K::ProofType).is_some() || f.child(K::Ident).is_some_and(named);
            let ty = f.children().find(|c| c.kind().is_type_node());
            let key = key(i, *f);
            let [a, b] = match ty {
                Some(ty) if !fixed && ty.children().any(|c| !c.is_token()) => {
                    whole.push(ty.text(*text));
                    parts.add(Tokens::capture(ty, text), path, &key)
                }
                _ => parts.unread(),
            };
            for (patterns, value) in patterns.iter_mut().zip([a, b]) {
                patterns.push(if tuple {
                    value
                } else {
                    quote!([key] ":" [value])
                });
            }
        }
        let Parts {
            proofs,
            facts,
            args: given_facts,
            ..
        } = parts;
        let bounded = |p: Node<'_>| {
            p.child(K::Ident)
                .is_some_and(|n| whole.contains(&n.text(*text)))
                .then_some(path)
        };
        let constraints = decl
            .child(K::WhereClause)
            .map(|n| Tokens::capture(n, text))
            .unwrap_or_default();
        let plain = generic_list(params, text, Some(&|_| None));
        let args = generic_list(params, text, None);
        let model = quote!("Snap<" [receiver] ">");
        let mut proof = quote!("_");
        if !all.is_empty() {
            let name = Tokens::capture(decl.child(K::Ident).unwrap(), text);
            let [a, b] = patterns;
            for (side, parts) in [("b", b), ("a", a)] {
                let parts = join(parts.into_iter(), quote!(","));
                let pattern = if tuple {
                    quote!([name] "(" [parts] ")")
                } else {
                    quote!([name] "{" [parts] "}")
                };
                proof = quote!("match" [Tokens::ident(side)] "{" [pattern] "=>" [proof] ", }");
            }
        }
        quote!(
            "impl" [generic_list(params, text, Some(&bounded))] [path] "for" [receiver] [constraints] "{"
            "fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) {"
            "logic fn" [equal] [plain] "(a:" [model] ", b:" [model] [facts] ") -> @(a === b)" [constraints] "{" [proof] "}"
            [proofs] [equal] [args] "(snap!(a), snap!(b)" [given_facts] ")"
            "} }"
        )
    }

    /// The fields that a proof field says are equal to something: `at` by
    /// `p: @(at === n)`. What it is equal to may name only the fields
    /// before it, so that no two fields give each other their value.
    fn given(&self, all: &[Node<'a>]) -> Vec<&'a str> {
        let names: Vec<&str> = all
            .iter()
            .filter_map(|f| Some(f.child(K::Ident)?.text(self.text)))
            .collect();
        let mut equations = vec![];
        for proof in all.iter().filter_map(|f| f.child(K::ProofType)) {
            for c in proof.children() {
                equated(c, &mut equations);
            }
        }
        equations
            .into_iter()
            .filter_map(|(field, value)| {
                let field = field.text(self.text);
                let at = names.iter().position(|n| *n == field)?;
                let mut used = vec![];
                idents(value, self.text, &mut used);
                (!used.iter().any(|u| names[at..].contains(u))).then_some(field)
            })
            .collect()
    }

    /// The variants without fields, where the derived `eq` compares their
    /// numbers ([`Numbers`]).
    ///
    /// A `match` in a `match` has an arm for each pair of variants, and
    /// checking it takes time in proportion to them. To compare numbers
    /// costs a few functions and lemmas for the enum, and then each variant
    /// is matched once. That pays from four variants on.
    pub(super) fn numbered(&self) -> bool {
        self.units().len() >= 4
    }

    fn units(&self) -> Vec<Tokens> {
        let variants = self.decl.child(K::VariantList);
        variants
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|n| n.kind() == K::Variant && fields_of(*n) == 0)
            .filter_map(|n| Some(Tokens::capture(n.child(K::Ident)?, self.text)))
            .collect()
    }

    /// Whether a law of the language item `relation` compares two different
    /// variants, and so names [`Laws::refute`].
    pub(super) fn refutes(&self, relation: &str) -> bool {
        matches!(
            relation,
            "logic.partial_equiv" | "logic.exact_equiv" | STRUCTURAL
        ) && self
            .decl
            .child(K::VariantList)
            .is_some_and(|l| l.children().filter(|n| n.kind() == K::Variant).count() > 1)
    }

    /// The implementation of the trait at `path`, the language item
    /// `relation`, for `receiver`. `laws` names how the law proofs read
    /// the relation and the parts' own laws (`gen.std.logical.laws`), and
    /// `numbers` what a numbered enum's `eq` compares.
    pub(super) fn expand(
        &self,
        relation: &str,
        path: &Tokens,
        receiver: &Tokens,
        bound: &Tokens,
        laws: &Laws<'_>,
        numbers: Option<&Numbers<'_>>,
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
                let body = match numbers {
                    Some(names) => self.numbered_eq(path, names),
                    None => compare(decl, text, Some(path), &|_| None),
                };
                quote!("fn eq(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) {" [body] "}")
            }
            "logic.partial_equiv" => {
                let body = compare(decl, text, None, &|_| None);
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
            STRUCTURAL => {
                let identical = law(decl, text, laws, path, Law::Identical);
                let model = |x: &str| modelled(&quote!("Self"), laws, Tokens::ident(x));
                quote!(
                    "logic fn identical(a: Snap<Self>, b: Snap<Self>, h: @(" [model("a")] "==" [model("b")] "))"
                    "-> @(a === b) {" [identical] "}"
                )
            }
            _ => Tokens::default(),
        };
        quote!("impl" [generics] [path] "for" [receiver] [constraints] "{" [method] "}")
    }

    /// The body of a numbered enum's `eq`. For `enum E { A, B, C(u8) }`, if
    /// two variants were enough:
    ///
    /// ```text
    /// logic fn number(a: ModelOf<E>) -> Int { match a { E::A => 0, E::B => 1, _ => 2 } }
    /// fn read(x: &E) -> (r: u32) gives(@(r === unfold!(number(x)))) {
    ///     match &x { E::A => 0, E::B => 1, _ => 2 }
    /// }
    /// logic fn compare(a: ModelOf<E>, b: ModelOf<E>, i: Int, h: @(!(i === 2)), hi: @(i === unfold!(number(a))))
    ///     -> @(decide!(unfold!(number(a)) === unfold!(number(b))) <==> a == b)
    /// { .. }
    /// match &self {
    ///     E::A => {
    ///         let j = read(&other);
    ///         let hi: @(0 === unfold!(number(self))) = _;
    ///         let _e = renumber(compare(self, other, 0, _, hi), 0, j, hi, _);
    ///         0 == j
    ///     }
    ///     ..
    ///     E::C(a0) => match &other { E::C(b0) => PartialEq::eq(&a0, &b0), _ => false },
    /// }
    /// ```
    ///
    /// The variants with fields share the number after the last. Without
    /// them `compare` needs no `i`, and `self` is read too, not matched.
    fn numbered_eq(&self, path: &Tokens, names: &Numbers<'_>) -> Tokens {
        let Self { decl, text, params } = self;
        let generics = generic_list(params, text, Some(&|_| Some(path)));
        let args = generic_list(params, text, None);
        let constraints = decl
            .child(K::WhereClause)
            .map(|n| Tokens::capture(n, text))
            .unwrap_or_default();
        let receiver = self.receiver();
        let name = Tokens::capture(decl.child(K::Ident).unwrap(), text);
        let units = self.units();
        let after = Tokens::index(units.len());
        let mixed = self.mixed();
        let Numbers {
            number,
            read,
            compare: compare_to,
            renumber,
            model_of,
        } = names;
        let of = |x: Tokens| quote!("unfold!(" [number] [args] "(" [x] "))");

        let mut arms = Tokens::default();
        let mut pairs = Tokens::default();
        for (i, unit) in units.iter().enumerate() {
            let pattern = quote!([name] "::" [unit]);
            arms.splice(&quote!([pattern] "=>" [Tokens::index(i)] ","));
            pairs.splice(&quote!(
                [pattern] "=> match b {" [pattern] "=> prove!(true <==> true), _ => prove!(false <==> false) },"
            ));
        }
        let mut own = Tokens::default();
        if mixed {
            arms.splice(&quote!("_ =>" [after] ","));
            pairs.splice(&quote!("_ => { let _hi: @(i ===" [after] ") = hi; unreachable(_) }"));
            own = quote!(", i: Int, h: @(!(i ===" [after] ")), hi: @(i ===" [of(quote!("a"))] ")");
        }
        let model = quote!([model_of] "<" [receiver] ">");
        let body = if mixed {
            compare(*decl, text, Some(path), &|unit| {
                let own = Tokens::index(unit);
                Some(quote!(
                    "let j =" [read] [args] "(&other);"
                    "let hi: @(" [own] "===" [of(quote!("self"))] ") = _;"
                    "let _e =" [renumber] "(" [compare_to] [args] "(self, other," [own] ", _, hi)," [own] ", j, hi, _);"
                    [own] "== j"
                ))
            })
        } else {
            quote!(
                "let i =" [read] [args] "(&self);"
                "let j =" [read] [args] "(&other);"
                "let _e =" [renumber] "(" [compare_to] [args] "(self, other), i, j, _, _);"
                "i == j"
            )
        };
        quote!(
            "logic fn" [number] [generics] "(a:" [model] ") -> Int" [constraints] "{ match a {" [arms] "} }"
            "fn" [read] [generics] "(x: &" [receiver] ") -> (r: u32) gives(@(r ===" [of(quote!("x"))] "))" [constraints]
            "{ match &x {" [arms] "} }"
            "logic fn" [compare_to] [generics] "(a:" [model] ", b:" [model] [own] ") -> @(decide!(" [of(quote!("a"))] "===" [of(quote!("b"))] ") <==> a == b)" [constraints]
            "{ match a {" [pairs] "} }"
            [body]
        )
    }

    /// Whether some variants have fields.
    fn mixed(&self) -> bool {
        let variants = self.decl.child(K::VariantList);
        variants
            .into_iter()
            .flat_map(|l| l.children())
            .any(|n| n.kind() == K::Variant && fields_of(n) != 0)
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

/// What [`Declaration::fungible`] writes for the fields of a struct that
/// their types make equal.
#[derive(Default)]
struct Parts {
    /// `let _h0 = <Entry as Fungible>::same(&a.body, &b.body);`
    proofs: Tokens,
    /// `, _h0: @(a.body === b.body)`
    facts: Tokens,
    /// `, _h0`
    args: Tokens,
    /// How many names there are in the patterns.
    names: usize,
}

impl Parts {
    /// The patterns, in the two values, of a field.
    fn unread(&mut self) -> [Tokens; 2] {
        let n = self.names;
        self.names += 1;
        ["a", "b"].map(|side| Tokens::ident(format!("_{side}{n}")))
    }

    /// The patterns of the field `key` of type `ty`, for which this adds
    /// the proof and the fact.
    fn add(&mut self, ty: Tokens, path: &Tokens, key: &Tokens) -> [Tokens; 2] {
        let fact = Tokens::ident(format!("_h{}", self.names));
        self.proofs.splice(
            &quote!("let" [fact] "= <" [ty] "as" [path] ">::same(&a." [key] ", &b." [key] ");"),
        );
        self.facts
            .splice(&quote!("," [fact] ": @(a." [key] "=== b." [key] ")"));
        self.args.splice(&quote!(","[fact]));
        self.unread()
    }
}

/// Each side of an equation that `n` says, with the other side.
fn equated<'a>(n: Node<'a>, out: &mut Vec<(Node<'a>, Node<'a>)>) {
    if !matches!(n.kind(), K::ParenExpr | K::BinExpr) {
        return;
    }
    let parts: Vec<Node<'_>> = n.children().filter(|c| !c.is_token()).collect();
    let says = |k: K| n.child(k).is_some();
    if says(K::EqEqEq) || says(K::EqEq) {
        if let [x, y] = parts[..] {
            out.extend([(x, y), (y, x)]);
        }
    } else if n.kind() == K::ParenExpr || says(K::Amp) {
        parts.into_iter().for_each(|c| equated(c, out));
    }
}

/// Every name in `n`.
fn idents<'a>(n: Node<'a>, text: &'a Input<'a>, out: &mut Vec<&'a str>) {
    if n.kind() == K::Ident {
        out.push(n.text(text));
    }
    for c in n.children() {
        idents(c, text, out);
    }
}

/// The names of the functions in a numbered enum's `eq`
/// ([`Declaration::numbered_eq`]), and of std's `renumber` and `ModelOf`.
pub(super) struct Numbers<'a> {
    pub(super) number: &'a Tokens,
    pub(super) read: &'a Tokens,
    pub(super) compare: &'a Tokens,
    pub(super) renumber: &'a Tokens,
    pub(super) model_of: &'a Tokens,
}

/// How many fields a variant has.
fn fields_of(variant: Node<'_>) -> usize {
    variant
        .child(K::TupleType)
        .map_or(0, |t| t.children().filter(|c| !c.is_token()).count())
}

/// How a derived law proof names what it uses: std's `refute` and `Model`,
/// and for a model's relation the `ModelOf` alias, at which each part's own
/// law is read.
pub(super) struct Laws<'a> {
    pub(super) refute: &'a Tokens,
    pub(super) model: &'a Tokens,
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
    /// `Structural::identical`: `model(a) == model(b)` makes `a === b`
    Identical,
}

impl Law {
    /// The values the law relates, in order.
    fn sides(self) -> &'static [&'static str] {
        match self {
            Law::Refl => &["a"],
            Law::Symm | Law::Exact | Law::Identical => &["a", "b"],
            Law::Trans => &["a", "b", "c"],
        }
    }

    /// The relations the law assumes, each with its proof, then the one it
    /// proves: for the last two, none, since they prove `===`.
    fn relations(self) -> (&'static [Assumed], Option<(&'static str, &'static str)>) {
        match self {
            Law::Refl => (&[], Some(("a", "a"))),
            Law::Symm => (&[("a", "b", "h")], Some(("b", "a"))),
            Law::Trans => (&[("a", "b", "h1"), ("b", "c", "h2")], Some(("a", "c"))),
            Law::Exact | Law::Identical => (&[("a", "b", "h")], None),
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
            Law::Identical => quote!("<" [ty] "as" [path] ">::identical(" [args] ", _)"),
        }
    }
}

/// What a relation says of the `n` parts of its sides, as [`compare`] writes
/// it: `part(x, i)` is part `i` of side `x`.
fn related(x: &str, y: &str, n: usize, part: &dyn Fn(&str, usize) -> Tokens) -> Tokens {
    let mut parts = (0..n).map(|i| quote!([part(x, i)] "==" [part(y, i)]));
    and(&mut parts, &|same| same)
}

/// The assumed relations, each as what it says of the parts:
/// `let _h: @(a.x == b.x && ..) = h;`. A derived relation computes
/// (`gen.derive.model.relations`), so its proof is one of that. In an arm
/// of a `match` on snapshots, whose facts still name the value matched, the
/// proof is `searched` for: the arm's equation leads to it.
fn opened(
    assumed: &[Assumed],
    n: usize,
    part: &dyn Fn(&str, usize) -> Tokens,
    searched: bool,
) -> Tokens {
    let mut out = Tokens::default();
    for (x, y, h) in assumed {
        let name = Tokens::ident(format!("_{h}"));
        let h = match searched {
            true => quote!("_"),
            false => Tokens::ident(*h),
        };
        out.splice(&quote!("let" [name] ": @(" [related(x, y, n, part)] ") =" [h] ";"));
    }
    out.splice(&prefixes(assumed, n, part));
    out
}

/// The model of the snapshot `x` of a value of type `ty`.
fn modelled(ty: &Tokens, laws: &Laws<'_>, x: Tokens) -> Tokens {
    quote!("<" [ty] "as" [laws.model] ">::model(" [x] ")")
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
/// struct, what each relation says of the fields and each field's law; for an
/// enum, a `match` on each value in turn, the same of the payload in each arm
/// with the same variant on every side, and in an arm with another variant,
/// the assumed relation, which is `false` there.
fn law(decl: Node<'_>, text: &Input<'_>, laws: &Laws<'_>, path: &Tokens, l: Law) -> Tokens {
    // `PartialEquiv`'s own laws are read through its path; `Equiv`'s
    // `refl` through `Equiv`'s
    let (assumed, proved) = l.relations();
    // the law from its parts' laws, all in scope
    let close = |n: usize, part: &dyn Fn(&str, usize) -> Tokens| match proved {
        Some((x, y)) => quote!("prove!(" [related(x, y, n, part)] ")"),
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
        let mut body = Tokens::default();
        for (tag, types) in &variants {
            // the same variant on every side: each payload's law
            let part = |x: &str, i: usize| Tokens::ident(format!("{x}{i}"));
            let said = |x: &str, i: usize| match l {
                Law::Identical => modelled(&types[i], laws, part(x, i)),
                _ => part(x, i),
            };
            let mut same = opened(assumed, types.len(), &said, matches!(l, Law::Identical));
            for (i, ty) in types.iter().enumerate() {
                let xs: Vec<Tokens> = sides
                    .iter()
                    .map(|s| Tokens::ident(format!("{s}{i}")))
                    .collect();
                let e = Tokens::ident(format!("_e{i}"));
                same.splice(&quote!("let" [e] "=" [l.of_part(ty, path, &xs)] ";"));
            }
            same.splice(&close(types.len(), &part));
            let mut arm = quote!("{" [same] "}");
            // inward from the last side: a `match` on each side after the
            // first, its other variants refuted by the relation before it
            for (k, side) in sides.iter().enumerate().skip(1).rev() {
                let mut other = Tokens::default();
                if several {
                    let (.., h) = assumed[k - 1];
                    let h = Tokens::ident(h);
                    // With all but the last side known to be alike, the
                    // relation to prove is that same `false`. No arm leaves
                    // a proof to search for: an enum has one for each pair
                    // of variants.
                    let proof = if proved.is_some() && k + 1 == sides.len() {
                        h
                    } else {
                        quote!("unreachable(" [laws.refute] "(" [h] "))")
                    };
                    other = match l {
                        // the snapshot of the other variant, as `_w`
                        Law::Identical => {
                            let model = |x| modelled(&quote!("Self"), laws, x);
                            let at = model(pattern(tag, types.len(), sides[0]));
                            let other = model(quote!("_w"));
                            quote!("_w => { let _h: @(" [at] "==" [other] ") = _; unreachable(" [laws.refute] "(_h)) },")
                        }
                        _ => quote!("_ =>" [proof] ","),
                    };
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
    // `exact` and `identical` match each side on its one constructor, since `===` of two
    // structs is read through constructions, and a struct value is not one
    // until it is matched; the other laws read the fields. The snapshots of
    // a struct without fields are one value already
    let bound = match l {
        Law::Exact => true,
        Law::Identical => !all.is_empty(),
        _ => false,
    };
    let part = |x: &str, i: usize| {
        if bound {
            Tokens::ident(format!("{x}{i}"))
        } else {
            let (x, key) = (Tokens::ident(x), &fields[i].0);
            quote!([x] "." [key])
        }
    };
    let said = |x: &str, i: usize| match l {
        Law::Identical => modelled(&fields[i].1, laws, part(x, i)),
        _ => part(x, i),
    };
    let mut out = opened(assumed, fields.len(), &said, false);
    for (i, (_, ty)) in fields.iter().enumerate() {
        let xs: Vec<Tokens> = l.sides().iter().map(|s| part(s, i)).collect();
        let e = Tokens::ident(format!("_e{i}"));
        out.splice(&quote!("let" [e] "=" [l.of_part(ty, path, &xs)] ";"));
    }
    out.splice(&close(fields.len(), &part));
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
    text: &Input<'_>,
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
            // A const parameter keeps its declared type. Only a type
            // parameter can take the derive's additional bound.
            if p.kind() == K::ConstParam {
                continue;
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

/// The parts of two values compared. `unit` gives another comparison for the
/// arm of a variant without fields, by its place among those.
fn compare(
    decl: Node<'_>,
    text: &Input<'_>,
    runtime_trait: Option<&Tokens>,
    unit: &dyn Fn(usize) -> Option<Tokens>,
) -> Tokens {
    // Use the resolved derive path even if the type has an inherent eq.
    let comparison = |left: Tokens, right: Tokens| match runtime_trait {
        Some(path) => quote!([path] "::eq(" [left] "," [right] ")"),
        None => quote!([left] "==" [right]),
    };
    let (a, b, borrow) = if runtime_trait.is_some() {
        (quote!("self"), quote!("other"), true)
    } else {
        (quote!("a"), quote!("b"), false)
    };
    fieldwise(decl, text, (a, b, borrow), &comparison, &|same| same, unit)
}

/// Two values of one variant with the same fields, decided.
fn decided(decl: Node<'_>, text: &Input<'_>) -> Tokens {
    let values = (quote!("a"), quote!("b"), false);
    let comparison = |left: Tokens, right: Tokens| quote!([left] "===" [right]);
    fieldwise(
        decl,
        text,
        values,
        &comparison,
        &|same| quote!("decide!(" [same] ")"),
        &|_| None,
    )
}

/// `a` and `b` have one variant, and each two of their compared fields are
/// the same by `comparison`; `whole` is about all the fields of a variant,
/// and `unit` is as [`compare`] has it. Where `a` and `b` are borrows, as
/// `borrowed` says, so are the names that the patterns bind, and `comparison`
/// is given borrows.
fn fieldwise(
    decl: Node<'_>,
    text: &Input<'_>,
    (a, b, borrowed): (Tokens, Tokens, bool),
    comparison: &dyn Fn(Tokens, Tokens) -> Tokens,
    whole: &dyn Fn(Tokens) -> Tokens,
    unit: &dyn Fn(usize) -> Option<Tokens>,
) -> Tokens {
    if let Some(variants) = decl.child(K::VariantList) {
        // `&*self` means the same before and after a borrowed name becomes
        // the borrow (RFC 0227)
        let star = if borrowed {
            quote!("&*")
        } else {
            Tokens::default()
        };
        let (a, b) = (quote!([star][a]), quote!([star][b]));
        let name = Tokens::capture(decl.child(K::Ident).unwrap(), text);
        let variants: Vec<_> = variants
            .children()
            .filter(|n| n.kind() == K::Variant)
            .collect();
        let mut arms = Tokens::default();
        let mut units = 0..;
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
            if count == 0
                && let Some(same) = units.next().and_then(unit)
            {
                arms.splice(&quote!([pattern("a")] "=> {" [same] "},"));
                continue;
            }
            let mut parts = (0..count).filter(|i| !proofs[*i]).map(|i| {
                comparison(
                    Tokens::ident(format!("a{i}")),
                    Tokens::ident(format!("b{i}")),
                )
            });
            let same = and(&mut parts, whole);
            let other = if variants.len() > 1 {
                quote!(", _ => false")
            } else {
                Tokens::default()
            };
            arms.splice(
                &quote!([pattern("a")] "=> match" [b] "{" [pattern("b")] "=>" [same] [other] "},"),
            );
        }
        return quote!("match" [a] "{" [arms] "}");
    }
    let mut parts = decl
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
            let lend = if borrowed {
                quote!("&")
            } else {
                Tokens::default()
            };
            comparison(quote!([lend][a] "." [key]), quote!([lend][b] "." [key]))
        });
    and(&mut parts, whole)
}

/// `whole` of the parts joined by `&&`, or `true` if there are none.
fn and(parts: &mut dyn Iterator<Item = Tokens>, whole: &dyn Fn(Tokens) -> Tokens) -> Tokens {
    let terms = join(parts, quote!("&&"));
    if terms.is_empty() {
        quote!("true")
    } else {
        whole(terms)
    }
}

/// The search reads the parts of a fact a few conjunctions deep: a longer
/// chain, the assumed relation opened to the `n` parts' comparisons, is
/// read through named prefixes of it, each a part of the one before.
/// `part(x, i)` is part `i` of side `x`.
fn prefixes(
    assumed: &[(&str, &str, &str)],
    n: usize,
    part: &dyn Fn(&str, usize) -> Tokens,
) -> Tokens {
    let mut out = Tokens::default();
    for (x, y, _) in assumed {
        let mut k = n.saturating_sub(3);
        while k >= 2 {
            let terms = related(x, y, k, part);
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
