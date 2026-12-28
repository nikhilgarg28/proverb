mod guard;

use super::{Declaration, K, Tokens, fields, join, quote};

/// The parameters of the derived implementation and its law use the
/// same field order. Each byte range denotes a part of the original
/// slice. Padding is never an input to a field's reader.
pub(crate) struct Reader<'a> {
    pub logical: &'a Tokens,
    pub mem: &'a Tokens,
    pub public: &'a Tokens,
    pub prefix: &'a str,
    pub goal: &'a Tokens,
    pub check: &'a Tokens,
}

struct Field {
    ty: Tokens,
    name: Tokens,
    offset: Tokens,
    width: Tokens,
    tail: bool,
    projection: Tokens,
}

impl Declaration<'_> {
    pub(in crate::comparison_derives) fn record_reader(
        &self,
        cx: &Reader<'_>,
        receiver: &Tokens,
        from: bool,
    ) -> Tokens {
        let (l, m, g) = (cx.logical, cx.mem, cx.goal);
        // With align alone, the single stored field begins at byte zero.
        let aligned = proverb_syntax::declared_align(self.decl).is_some()
            && !self
                .decl
                .children()
                .filter(|n| n.kind() == K::Attr)
                .flat_map(|a| a.children())
                .any(|t| matches!(t.text(self.text), "C" | "transparent"));
        let parts: Vec<_> = fields(self.decl)
            .enumerate()
            .filter_map(|(i, f)| {
                let t = f.children().find(|n| n.kind().is_type_node())?;
                let ty = Tokens::capture(t, self.text);
                let tail = t.kind() == K::SliceType || t.text(self.text) == "str";
                let name = f
                    .child(K::Ident)
                    .map_or_else(|| Tokens::index(i), |n| Tokens::capture(n, self.text));
                let width = quote!([m]"::layout_size<"[ty]">()");
                let offset = if aligned {
                    quote!("0")
                } else {
                    quote!("offset_of!(" [receiver] ","[name]")")
                };
                let projection = match t.text(self.text) {
                    "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => quote!(".as_nat()"),
                    "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => quote!(".as_int()"),
                    _ => Tokens::default(),
                };
                Some(Field {
                    projection,
                    ty,
                    name,
                    offset,
                    width,
                    tail,
                })
            })
            .collect();
        let list = quote!([l]"::List<"[l]"::Snap<u8>>");
        let read = quote!([m]"::TryFromBytes");
        let reader = quote!("<"[receiver]" as "[read]">");
        let unsized_tail = parts.last().is_some_and(|f| f.tail);
        let input = |b: &Tokens, f: &Field| {
            let Field { offset, width, .. } = f;
            if f.tail {
                quote!([b])
            } else {
                quote!([m]"::part("[b]","[offset]","[width]")")
            }
        };
        let valid = |b: &Tokens, f: &Field| {
            let ty = &f.ty;
            quote!("<"[ty]" as "[read]">::valid("[input(b,f)]")")
        };
        let known = |b: &Tokens| quote!([m]"::fits<"[receiver]">("[l]"::len("[b]"))");
        let b = quote!("b");
        let fits = known(&b);
        let (generics, constraints) = self.byte_head();
        let repr = quote!([m]"::layout_fits<"[receiver]">()");
        let conjunction = |terms: Vec<Tokens>| {
            if terms.is_empty() {
                quote!("0 === 0")
            } else {
                join(terms.into_iter(), quote!("&&"))
            }
        };
        let mut guards = Vec::new();
        if parts.is_empty() {
            for field in self
                .decl
                .child(K::FieldList)
                .into_iter()
                .flat_map(|n| n.children())
            {
                if let Some(p) = field
                    .proof_annotation()
                    .and_then(|p| p.children().find(|n| !n.is_token()))
                {
                    guards.push(Tokens::capture(p, self.text));
                }
            }
        }
        let guarded = guard::Guarded::new(self, cx, receiver, &parts);
        let requirements = |x: &Tokens| {
            conjunction(
                parts
                    .iter()
                    .map(|f| valid(x, f))
                    .chain(guarded.statements(x))
                    .chain(guards.iter().map(|g| quote!("("[g]")")))
                    .collect(),
            )
        };
        let values = requirements(&b);
        let open = quote!("prove!(_) by |g: "[g]"| g.open(names!(" [reader]"::valid)).check()");
        // The enclosing range premise is only available in the proof.
        // check_field also checks the runtime extent before subslicing.
        let bounds = |i: usize, f: &Field| {
            if unsized_tail {
                return Tokens::default();
            }
            let Field {
                ty, offset, width, ..
            } = f;
            let bound = Tokens::ident(format!("_bound{i}"));
            quote!("let "[bound]": @("[m]"::layout_fits<"[ty]">() && "[offset]"+"[width]" <= "[m]"::layout_size<"[receiver]">()) = prove!(_) by "[cx.check]";")
        };
        if from {
            let mut facts = Tokens::default();

            for (i, f) in parts.iter().enumerate() {
                let Field { ty, offset, .. } = f;
                let fact = Tokens::ident(format!("_valid{i}"));
                if f.tail {
                    facts.splice(&quote!("let "[fact]" = <"[ty]" as "[m]"::FromBytes>::any(b,n);"));

                    continue;
                }
                facts.splice(&quote!(
                    [bounds(i,f)]"let "[fact]" = "[m]"::any_part<"[ty]">(b,"[offset]",_);"
                ));
            }
            let proof = if unsized_tail {
                facts
            } else {
                quote!("let _len = prove!(" [l]"::len(b) === "[m]"::layout_size<"[receiver]">());
                    let _fields: @("[repr]" ==> ("[values]")) = |_range| {"[facts]" _ };")
            };
            return quote!("impl"[generics][m]"::FromBytes for "[receiver][constraints]"{
                logic fn any(b:"[list]", n: @("[m]"::fits<Self>("[l]"::len(b)))) -> @(<Self as "[read]">::valid(b)) {
                    "[proof]"
                    let _opened: @(unfold!(" [reader]"::valid(b))) = _;"
                    [open]"
                }
            }");
        }

        let read_fields = |x: &Tokens| {
            conjunction(
                parts
                    .iter()
                    .map(|f| {
                        let Field { ty, name, .. } = f;
                        quote!("<"[ty]" as "[read]">::reads("[input(&b,f)]","[x]"."[name]")")
                    })
                    .collect(),
            )
        };
        let reads = read_fields(&quote!("x"));
        // A read determines each stored field. Open both hypotheses
        // at the layout bound, then eliminate the two records so that
        // equality of their components determines the snapshots. Proof
        // fields are irrelevant and never read from the byte stream.
        let mut equal = Tokens::default();
        if !parts.is_empty() {
            for (subject, proof) in [("x", "_p"), ("y", "_q")] {
                let var = |name: &str| Tokens::ident(format!("_{name}_{subject}"));
                let x = Tokens::ident(subject);
                let h = Tokens::ident(proof);
                let (expand, facts) = (var("expand"), var("facts"));
                let p = quote!([reader]"::reads(b,"[x]")");
                equal.splice(&quote!(
                    "let "[expand]" = prove!(" [p]" ==> unfold!(" [p]")) by |g:"[g]"| g.open(names!(" [reader]"::reads)).check();"
                    "let "[facts]" = "[expand]"("[h]");"
                ));
                if !unsized_tail {
                    let (at, fields) = (var("at"), var("fields"));
                    equal.splice(&quote!(
                        "let "[at]": @("[repr]" ==> ("[read_fields(&x)]")) = _;"
                        "let "[fields]" = "[at]"(_fits);"
                    ));
                }
            }
            for (i, f) in parts.iter().enumerate() {
                let Field { ty, name, .. } = f;
                let eq = Tokens::ident(format!("_eq{i}"));
                if self.generic() {
                    equal.splice(&bounds(i, f));
                }
                equal.splice(&quote!(
                    "let "[eq]" = "[m]"::reads_one<"[ty]">("[input(&b,f)]",x."[name]",y."[name]",_,_,_);"
                ));
            }
        }
        let record = Tokens::capture(self.decl.child(K::Ident).unwrap(), self.text);
        let pattern = quote!([record]"{..}");
        let one = quote!(
            "logic fn one(b:"[list]",x:"[l]"::Snap<Self>,y:"[l]"::Snap<Self>,
              _p:@(<Self as "[read]">::reads(b,x)),_q:@(<Self as "[read]">::reads(b,y)),_fits:@("[m]"::layout_fits<Self>())) -> @(x === y) {"
              [equal]
              "match x {"[pattern]" => match y {"[pattern]" => prove!(_) by |g:"[g]"| g.substitute().check()}}
            }"
        );
        let bytes = quote!("<[u8] as "[m]"::IntoBytes>::bytes(snap!(b))");
        let xs = quote!("xs");
        let runtime = requirements(&xs);
        let mut proof_steps = Tokens::default();
        let mut checks = Tokens::default();
        let mut params = Tokens::default();
        let mut result = Tokens::default();
        for (i, f) in parts.iter().enumerate() {
            let Field { ty, offset, .. } = f;
            let proof = Tokens::ident(format!("_part{i}"));
            params.splice(&quote!(","[proof]": @("[valid(&b,f)]")"));
            let yes = Tokens::ident(format!("_ok{i}"));
            let tested = Tokens::ident(format!("_test{i}"));
            let known = Tokens::ident(format!("_known{i}"));
            let check = if f.tail {
                quote!("<"[ty]" as "[read]">::check(&b)")
            } else {
                quote!([m]"::check_field<"[ty]">(&b,"[offset]")")
            };
            checks.splice(&quote!("let "[yes]" = "[check]";"));
            if f.tail || guarded.present() {
                // A guard needs this implication again when reading
                // the tested prefix. A tail has no statically known size.
                let condition = if f.tail {
                    quote!([m]"::layout_fits<"[ty]">()")
                } else {
                    let width = &f.width;
                    quote!("("[m]"::layout_fits<"[ty]">() && "[offset]"+"[width]" <= b.len())")
                };
                checks.splice(&quote!(
                    "let "[tested]": @("[condition]" ==> ("[yes]" <==> "[valid(&xs,f)]")) = _;"
                ));
                proof_steps.splice(&quote!([bounds(i,f)]"let "[known]" = "[tested]"(_);"));
            } else {
                proof_steps.splice(&quote!(
                    [bounds(i,f)]"let "[known]" = "[m]"::checked_part<"[ty]">(xs,b.len(),"[offset]","[yes]",_,_);"
                ));
            }
            result = if result.is_empty() {
                yes
            } else {
                quote!([m]"::both("[result]","[yes]")")
            };
        }
        for (i, p) in guards.iter().enumerate() {
            let ident = Tokens::ident(format!("{}Check{i}", cx.prefix));
            let h = Tokens::ident(format!("_guard{i}"));
            params.splice(&quote!(","[h]": @("[p]")"));
            let step = quote!([receiver]"::"[ident]"()");
            result = if result.is_empty() {
                step
            } else {
                quote!("("[result]" && "[step]")")
            };
        }
        for (i, p) in guarded.statements(&b).enumerate() {
            let h = Tokens::ident(format!("_guard{i}"));
            params.splice(&quote!(","[h]": @("[p]")"));
        }
        if result.is_empty() {
            result = quote!("true");
        }
        let body = |terms: &Tokens| {
            if unsized_tail {
                quote!([terms])
            } else {
                quote!([fits]" && ("[repr]" ==> ("[terms]"))")
            }
        };
        let length_check = if unsized_tail {
            Tokens::default()
        } else {
            quote!("let _bytes = "[m]"::byte_slice(snap!(b)); let _repr = prove!(" [l]"::snapshots(snap!(b)) === xs);
                    let _size: @("[l]"::len(xs) === b.len()) = "[l]"::subst(_repr, |q:"[list]"| "[l]"::len(q) === b.len(), _);
                    if b.len() != "[m]"::size_of<"[receiver]">() {
                        let _opened: @(!unfold!(" [reader]"::valid(xs))) = _;
                        let _bad: @(!"[reader]"::valid(xs)) = "[open]";
                        return false;
                    }"
            )
        };
        let length_proof = if unsized_tail {
            Tokens::default()
        } else {
            quote!("let _len = prove!(" [known(&xs)]");")
        };
        let finish = if guarded.present() {
            let data = conjunction(parts.iter().map(|f| valid(&xs, f)).collect());
            guarded.check(
                &result,
                &data,
                &proof_steps,
                &repr,
                &quote!([reader]"::valid(xs)"),
                &open,
            )
        } else {
            quote!(
                    "let yes = "[result]";
                    let _opened: @("[repr]" ==> (yes <==> unfold!(" [reader]"::valid(xs)))) = |_range| {"
                        [proof_steps][length_proof]
                        "let _values = prove!(yes <==> ("[runtime]"));
                        _
                    };
                    let _tested: @("[repr]" ==> (yes <==> "[reader]"::valid(xs))) = "[open]";
                    yes
                    "
            )
        };
        let public = cx.public;
        quote!(
            "impl"[generics][read]" for "[receiver][constraints]"{
                logic fn valid(b:"[list]") -> Prop {"[body(&values)]"}
                logic fn reads(b:"[list]", x: "[l]"::Snap<Self>) -> Prop {"[body(&reads)]"}"
                [one]
                "fn check(b: &[u8]) -> (ok: bool)
                    gives(@("[m]"::layout_fits<Self>() ==> (ok <==> <Self as "[read]">::valid("[bytes]"))))
                {
                    let xs: "[list]" = "[bytes]";"
                    [length_check]
                    [checks]
                    [finish]"
                }
            }
            impl"[generics][receiver][constraints]"{"
                [guarded.declarations()]
                [public]"logic fn valid_parts(b:"[list]", _length: @("[fits]")"[params]") -> @("[reader]"::valid(b)){
                    let _opened: @(unfold!(" [reader]"::valid(b))) = _;"
                    [open]
                "}
            }"
        )
    }
}
