use super::{Declaration, K, Reader, Tokens, join, quote};

impl Declaration<'_> {
    /// An enum can have gaps and negative tags. The byte checks
    /// use the representation of the declared tag, not the variant index.
    pub(in crate::comparison_derives) fn tag_reader(
        &self,
        cx: &Reader<'_>,
        receiver: &Tokens,
    ) -> Option<Tokens> {
        let (tag, c_layout) = proverb_syntax::declared_tag(self.decl, self.text)?;
        let tag_ty = Tokens::capture(tag, self.text);
        let (l, m, g) = (cx.logical, cx.mem, cx.goal);
        let (bits, suffix) = match tag.text(self.text) {
            "u8" | "i8" => (8, "8"),
            "u16" | "i16" => (16, "16"),
            "u32" | "i32" => (32, "32"),
            "u64" | "i64" => (64, "64"),
            "usize" | "isize" => (64, "_word"),
            _ => return None,
        };
        let code = Tokens::ident(format!("code{suffix}"));
        let read_code = Tokens::ident(format!("read_code{suffix}"));
        let name = Tokens::capture(self.decl.child(K::Ident)?, self.text);
        let list = quote!([l]"::List<"[l]"::Snap<u8>>");
        let read = quote!([m]"::TryFromBytes");
        let reader = quote!("<"[receiver]" as "[read]">");
        let (generics, constraints) = self.byte_head();
        let b = quote!("b");
        let xs = quote!("xs");
        let tags = self.explicit_tags();
        let value = |v: i128, runtime: bool| {
            let bits = (v as u128) & ((1u128 << bits) - 1);
            let wide = Tokens::integer(bits);
            if suffix != "_word" || bits <= u32::MAX as u128 {
                return wide;
            }
            // A negative isize has different representations on the
            // two pointer widths. Decide this in the target program.
            let short = Tokens::integer(bits & u32::MAX as u128);
            if runtime {
                quote!([m]"::select_word("[short]","[wide]")")
            } else {
                quote!([m]"::word_tag("[short]","[wide]")")
            }
        };
        let predicate =
            |data: &Tokens, v: i128| quote!([m]"::"[code]"("[data]") === "[value(v,false)]);
        let bytes = quote!("<[u8] as "[m]"::IntoBytes>::bytes(snap!(b))");
        let mut alternatives = Vec::new();
        let subst = quote!("prove!(_) by |g:"[g]"| g.substitute().check()");
        let mut arms = Tokens::default();
        let mut steps = Tokens::default();
        let mut found: Option<(Tokens, Tokens, Tokens)> = None;
        for (i, (variant, tag)) in tags.iter().enumerate() {
            let case = Tokens::capture(variant.child(K::Ident)?, self.text);
            let mut test = predicate(&xs, *tag);
            let mut valid = predicate(&b, *tag);
            let mut reads = predicate(&b, *tag);
            let mut ok = Tokens::ident(format!("_is{i}"));
            let mut proof = Tokens::ident(format!("_tag{i}"));
            let val = Tokens::ident(format!("_v{i}"));
            let repr = Tokens::ident(format!("_repr{i}"));
            let eq = Tokens::ident(format!("_eq{i}"));
            steps.splice(&quote!(
                "let "[val]": u64 = "[value(*tag,true)]";"
                "let "[repr]" = prove!("[val]" === "[value(*tag,false)]");"
                "let "[ok]" = tag == "[val]";"
                "let "[eq]" = prove!("[ok]" <==> tag === "[val]");"
                "let "[proof]": @("[ok]" <==> "[test]") = "[subst]";"
            ));
            // A variant is a C record in the payload union. The
            // union starts at the next aligned byte after the tag.
            // Carry the tag test into the field conjunction, including
            // fields whose width is zero.
            let mut pattern = vec![];
            let head = quote!([m]"::layout_size<"[tag_ty]">()");
            let head_size = quote!([m]"::size_of<"[tag_ty]">()");
            let mut end = None;
            for (j, field) in variant
                .child(K::TupleType)
                .into_iter()
                .flat_map(|t| t.children())
                .filter(|n| n.kind().is_type_node())
                .enumerate()
            {
                if field.kind() == K::ProofType {
                    return None;
                }
                let id = |s: &str| Tokens::ident(format!("_{s}{i}x{j}"));
                let ty = Tokens::capture(field, self.text);
                let x = id("value");
                let at = id("at");
                let place = id("place");
                let yes = id("ok");
                let check = id("check");
                let bound = id("bound");
                let verified = id("valid");
                let all = id("all");
                let known = id("known");
                let width = quote!([m]"::layout_size<"[ty]">()");
                // Most tags have size equal to alignment, so the first
                // field starts at the enum alignment. A 64-bit tag may
                // be aligned to four on 32-bit targets.
                let round = match &end {
                    Some((p, a)) => Some((p, a, &ty)),
                    None if bits == 64 && suffix != "_word" => Some((&head, &head_size, receiver)),
                    None => None,
                };
                let offset = if let Some((p, a, t)) = round {
                    let align = quote!([m]"::layout_align<"[t]">()");
                    let start = id("start");
                    let prefix = id("prefix");
                    let within = id("within");
                    let extent = id("extent");
                    let reverse = id("reverse");
                    let rounded = id("rounded");
                    let next = |n: &Tokens| quote!("(("[n]" + "[l]"::pred("[align]")) / "[align]" * "[align]")");
                    let q = quote!("q");
                    let pos = next(p);
                    steps.splice(&quote!(
                        "let "[start]" = "[a]";"
                        "let "[prefix]" = prove!("[start]" === "[p]");"
                        "let "[at]" = "[m]"::payload_offset<"[t]">("[start]");"
                        "let "[rounded]" = "[l]"::subst("[prefix]", |q:"[l]"::Nat| "[at]" === "[next(&q)]", _);"
                        "let "[place]": @("[at]" === "[pos]") = _;"
                        "let "[reverse]": @("[pos]" === "[at]") = _;"
                        "let "[extent]": @("[pos]"+"[width]" <= "[m]"::layout_size<"[receiver]">()) = _;"
                        "let "[within]" = "[l]"::subst("[reverse]", |q:"[l]"::Nat| q+"[width]" <= "[m]"::layout_size<"[receiver]">(), "[extent]");"
                    ));
                    pos
                } else {
                    let pos = quote!([m]"::layout_align<"[receiver]">()");
                    steps.splice(&quote!(
                        "let "[at]" = "[m]"::align_of<"[receiver]">();"
                        "let "[place]" = prove!("[at]" === "[pos]");"
                    ));
                    pos
                };
                end = Some((
                    quote!([offset]"+"[width]),
                    quote!([at]"+"[m]"::size_of<"[ty]">()"),
                ));
                let part =
                    |data: &Tokens, pos: &Tokens| quote!([m]"::part("[data]","[pos]","[width]")");
                let accepts = |data: &Tokens, pos: &Tokens| quote!("<"[ty]" as "[read]">::valid("[part(data,pos)]")");
                let q = quote!("q");
                test = quote!("("[test]" && "[accepts(&xs,&offset)]")");
                valid = quote!("("[valid]" && "[accepts(&b,&offset)]")");
                reads = quote!("("[reads]" && <"[ty]" as "[read]">::reads("[part(&b,&offset)]","[x]"))");
                pattern.push(x);
                steps.splice(&quote!(
                    "let "[yes]" = "[m]"::check_field<"[ty]">(&b,"[at]");"
                    "let "[check]": @(("[m]"::layout_fits<"[ty]">() && "[at]"+"[width]" <= b.len()) ==> ("[yes]" <==> "[accepts(&bytes,&at)]")) = _;"
                    "let "[bound]" = "[check]"(_);"
                    "let "[verified]" = "[l]"::subst("[place]", |q:"[l]"::Nat| "[yes]" <==> "[accepts(&xs,&q)]","[bound]");"
                    "let "[all]" = "[m]"::both("[ok]","[yes]");"
                    "let "[known]": @("[all]" <==> "[test]") = _;"
                ));
                ok = all;
                proof = known;
            }
            let bindings = if pattern.is_empty() {
                Tokens::default()
            } else {
                quote!("("[join(pattern.into_iter(),quote!(","))]")")
            };
            arms.splice(&quote!([name]"::"[case][bindings]"=>"[reads]","));
            alternatives.push(valid);
            found = Some(if let Some((before, p, seen)) = found {
                let any = Tokens::ident(format!("_any{i}"));
                let known = Tokens::ident(format!("_seen{i}"));
                steps.splice(&quote!("let "[any]" = "[m]"::either("[before]","[ok]");"
                    "let "[known]" = "[m]"::disjoin("[p]","[test]","[before]","[ok]","[any]","[seen]","[proof]",_);"));
                (any, quote!("("[p]" || "[test]")"), known)
            } else {
                (ok, test, proof)
            });
        }
        let (yes, tests, seen) = found?;
        let law = if !c_layout
            && !self.generic()
            && matches!(tag.text(self.text), "u8" | "u16" | "u32" | "u64")
            && tags
                .iter()
                .all(|(v, n)| v.child(K::TupleType).is_none() && (0..(1i128 << bits)).contains(n))
        {
            tag_law(
                cx,
                receiver,
                bits,
                tags.iter().map(|(_, n)| *n as u128).collect(),
            )
        } else {
            Tokens::default()
        };
        let choices = join(alternatives.into_iter(), quote!("||"));
        let open = quote!("prove!(_) by |g:"[g]"| g.open(names!(" [reader]"::valid)).check()");
        let fits = quote!([m]"::fits<"[receiver]">("[l]"::len(b))");
        Some(quote!(
            "impl"[generics][read]" for "[receiver][constraints]"{
                logic fn valid(b:"[list]") -> Prop {"[fits]" && ("[choices]")}
                logic fn reads(b:"[list]", x:"[l]"::Snap<Self>) -> Prop {
                    "[fits]" && (match x {"[arms]"})
                }
                fn check(b:&[u8]) -> (ok:bool)
                    gives(@("[m]"::layout_fits<Self>() ==> (ok <==> <Self as "[read]">::valid("[bytes]"))))
                {
                    let _bytes = "[m]"::byte_slice(snap!(b));
                    let xs:"[list]" = "[bytes]";
                    let _repr = prove!(" [l]"::snapshots(snap!(b)) === xs);
                    let _size: @("[l]"::len(xs) === b.len()) = "[l]"::subst(_repr, |q:"[list]"| "[l]"::len(q) === b.len(), _);
                    if b.len() != "[m]"::size_of<"[receiver]">() {
                        let _opened: @(!unfold!(" [reader]"::valid(xs))) = _;
                        let _bad: @(!"[reader]"::valid(xs)) = "[open]";
                        return false;
                    }
                    let tag = "[m]"::"[read_code]"(&b);
                    let _n = prove!(tag === "[m]"::"[code]"("[l]"::snapshots(snap!(b))));
                    let _number: @(tag === "[m]"::"[code]"(xs)) = "[l]"::subst(_repr, |q:"[list]"| tag === "[m]"::"[code]"(q), _n);"
                    [steps]
                    "let _len = prove!(" [m]"::fits<"[receiver]">("[l]"::len(xs)));
                    let _opened: @("[yes]" <==> unfold!(" [reader]"::valid(xs))) = "
                        [m]"::with_length("[m]"::fits<"[receiver]">("[l]"::len(xs)),"[tests]","[yes]",_len,"[seen]");
                    let _tested: @("[yes]" <==> "[reader]"::valid(xs)) = "[open]";"
                    [yes]
                "}
            }"
            [law]
        ))
    }
}

/// The caller proves a disjunction of intervals. Inside the derive,
/// split each interval into its individual tags, so the public rule
/// never has to expose the definition of valid to proof search.
fn tag_law(cx: &Reader<'_>, receiver: &Tokens, width: u32, mut tags: Vec<u128>) -> Tokens {
    let (l, m, g) = (cx.logical, cx.mem, cx.goal);
    let law = Tokens::ident(format!("{}ValidTag", cx.prefix));
    let int = Tokens::ident(format!("u{width}"));
    let code = Tokens::ident(format!("code{width}"));
    let inverse = Tokens::ident(format!("code_of_u{width}"));
    let value = quote!([m]"::"[code]"(y)");
    let reader = quote!("<"[receiver]" as "[m]"::TryFromBytes>");
    let writer = quote!("<"[int]" as "[m]"::IntoBytes>::bytes(x)");
    let max = (1u128 << width) - 1;
    tags.sort_unstable();
    let mut runs = Vec::new();
    for n in tags {
        match runs.last_mut() {
            Some((_, hi)) if n == *hi + 1 => *hi = n,
            _ => runs.push((n, n)),
        }
    }
    let interval = |n: &Tokens, (lo, hi): (u128, u128)| {
        let a = Tokens::integer(lo);
        let b = Tokens::integer(hi);
        match (lo, hi) {
            _ if lo == hi => quote!([n]" === "[a]),
            (0, _) => quote!([n]" < "[Tokens::integer(hi+1)]),
            _ if hi == max => quote!([a]" <= "[n]),
            _ => quote!("("[a]" <= "[n]" && "[n]" <= "[b]")"),
        }
    };
    let condition = |n: &Tokens| join(runs.iter().map(|&r| interval(n, r)), quote!("||"));
    let mut proof = Tokens::default();
    for (i, &(lo, hi)) in runs.iter().enumerate().rev() {
        let mut inside = Tokens::default();
        if lo != hi {
            for n in (lo..=hi).rev() {
                let eq = quote!("let _tag = prove!("[value]" === "[Tokens::integer(n)]") by |g:"[g]"|g.linear(); _");
                inside = if n == hi {
                    eq
                } else {
                    quote!("if decide!("[value]" < "[Tokens::integer(n+1)]") {"[eq]"} else {"[inside]"}")
                };
            }
        } else {
            inside.splice(&quote!("_"));
        }
        let cond = interval(&value, (lo, hi));
        if i + 1 != runs.len() {
            proof = quote!("if decide!("[cond]") {"[inside]"} else {"[proof]"}");
        } else if i != 0 {
            proof = quote!("let _last: @("[cond]") = _;"[inside]);
        } else {
            proof = inside;
        }
    }
    let range = condition(&quote!("x.as_nat()"));
    let hypothesis = if runs == [(0, max)] {
        quote!("let _h = prove!("[range]");")
    } else {
        Tokens::default()
    };
    let premise = if runs == [(0, max)] {
        Tokens::default()
    } else {
        quote!(", _h: @("[range]")")
    };
    quote!(
        "logic fn "[law]"(x:"[l]"::Snap<"[int]">"[premise]") -> @("[reader]"::valid("[writer]")) {"
            [hypothesis]
            "let _length = "[m]"::bytes_len<"[int]">(x);
            let y:"[l]"::List<"[l]"::Snap<u8>> = "[writer]";
            let _code = "[m]"::"[inverse]"(x);
            let _range: @("[condition(&value)]") = "[l]"::subst(_code,|n:"[l]"::Nat|"[condition(&quote!("n"))]",_h);
            let _tags: @(unfold!(" [reader]"::valid(y))) = {"[proof]"};
            prove!(_) by |g:"[g]"| g.open(names!(" [reader]"::valid)).check()
        }"
    )
}
