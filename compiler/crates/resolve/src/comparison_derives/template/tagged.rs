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
        let digits = Tokens::ident(format!("code_of_{}", tag.text(self.text)));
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
            // Complement |v| - 1 at the target width. This also keeps the
            // comparison in Nat. Subtraction produces Int, which can
            // force reduction of a symbolic word during substitution.
            if suffix == "_word" && v < 0 {
                let distance = Tokens::integer(v.unsigned_abs() - 1);
                let encoded = quote!("("[m]"::USIZE_MAX ^ "[distance]")");
                if runtime {
                    return quote!("("[encoded]" as u64)");
                }
                return encoded;
            }
            Tokens::integer((v as u128) & ((1u128 << bits) - 1))
        };
        let predicate =
            |data: &Tokens, v: i128| quote!([m]"::"[code]"("[data]") === "[value(v,false)]);
        let bytes = quote!("<[u8] as "[m]"::IntoBytes>::bytes(snap!(b))");
        let mut alternatives = Vec::new();
        let mut payloads = Tokens::default();
        let mut equal = Tokens::default();
        let mut sound = Tokens::default();
        let mut complete = Tokens::default();
        let choice = |i: usize| Tokens::ident(format!("_choice{i}"));
        let mut arms = Tokens::default();
        let mut cases = Tokens::default();
        let tag_bytes = quote!("<"[tag_ty]" as "[m]"::IntoBytes>::bytes");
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
                // Rewrite only the raw tag and the compared constant. General
                // substitution can try to evaluate code_word on symbolic bytes.
                "let "[proof]": @("[ok]" <==> "[test]") = "
                    [l]"::subst(_number, |w:"[l]"::Nat| "[ok]" <==> w === "[value(*tag,false)]","
                        [l]"::subst("[repr]", |v:"[l]"::Nat| "[ok]" <==> tag === v, "[eq]"));"
            ));
            // A variant is a C record in the payload union. The
            // union starts at the next aligned byte after the tag.
            // Carry the tag test into the field conjunction, including
            // fields whose width is zero.
            let mut pattern = vec![];
            let mut second = vec![];
            let mut proofs = Tokens::default();
            let mut facts = Tokens::default();
            let mut payload_reads = Vec::new();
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
                // An integer representation alone permits fields with
                // no storage. The numeric rule must still account for
                // every field, even one in a different variant.
                if !c_layout {
                    let input = quote!("<"[tag_ty]" as "[m]"::IntoBytes>::bytes(x)");
                    let premise = id("field");
                    payloads.splice(&quote!(", "[premise]": @("[accepts(&input,&offset)]")"));
                }
                test = quote!("("[test]" && "[accepts(&xs,&offset)]")");
                valid = quote!("("[valid]" && "[accepts(&b,&offset)]")");
                reads = quote!("("[reads]" && <"[ty]" as "[read]">::reads("[part(&b,&offset)]","[x]"))");
                payload_reads.push(quote!(
                    "match <"[ty]" as "[read]">::complete("[part(&b,&offset)]",_,_) {
                        Exists::Witness("[x]") @ "[id("reading")]" => "
                ));
                let y = id("other");
                let same = id("same");
                proofs.splice(&quote!(
                    "let "[same]" = "[m]"::reads_one<"[ty]">("[part(&b,&offset)]","[x]","[y]",_,_,_);"
                ));
                let sound = id("sound");
                facts.splice(&quote!(
                    "let "[sound]" = "[m]"::reads_valid<"[ty]">("[part(&b,&offset)]","[x]",_);"
                ));
                second.push(y);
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
            if cx.writes {
                reads = quote!("b === "[tag_bytes]"("[literal(*tag)]")");
                facts.splice(&quote!(
                    "let _bytes: @("[reads]") = _;"
                    "let _n = "[m]"::"[digits]"("[literal(*tag)]");"
                    "let _code = "[l]"::congr(_bytes, |ys:"[list]"| "[m]"::"[code]"(ys));"
                    "let _this: @("[predicate(&b,*tag)]") = _;"
                ));
                cases.splice(&quote!([name]"::"[case]"=> prove!(_) by |g:"[g]"| g.open(names!("
                        [reader]"::reads, <"[receiver]" as "[m]"::ByteRepresentation>::represents, <"[receiver]" as "[m]"::IntoBytes>::bytes)).check(),"));
            }
            // Validity joins the cases with a left-associated disjunction.
            // Open only the chosen case. Each payload field gets its own
            // reading, including fields with a zero-width representation.
            let tag_proof = if cx.writes {
                let unique = Tokens::ident(format!("same_code{suffix}"));
                let data = quote!([tag_bytes]"("[literal(*tag)]")");
                quote!(
                    "let _count = "[m]"::bytes_len<"[tag_ty]">("[literal(*tag)]");
                     let _code = "[m]"::"[digits]"("[literal(*tag)]");
                     let _digits: @("[predicate(&data,*tag)]") = _;
                     let _encoded = "[m]"::"[unique]"(b,"[data]",_,_,_);"
                )
            } else {
                Tokens::default()
            };
            let mut build = quote!(
                "{"[tag_proof]"
                let _snapshot: "[l]"::Snap<Self> = "[name]"::"[case][bindings]";
                let _read = prove!(" [reader]"::reads(b,_snapshot))
                    by |g:"[g]"|g.open(names!(" [reader]"::reads)).check();
                Exists::Witness(_snapshot) @ _read }"
            );
            for payload in payload_reads.into_iter().rev() {
                build = quote!([payload][build]", }");
            }
            complete = if i == 0 {
                build
            } else {
                quote!(
                    "match "[choice(i)]"{
                        Or::Left @ "[choice(i-1)]" => "[complete]",
                        Or::Right @ _case => "[build]",
                    }"
                )
            };
            sound.splice(&quote!(
                [name]"::"[case][bindings]"=> |_branch| {"
                [facts]"let _choice: @("[valid]") = _; _ },"
            ));
            arms.splice(&quote!([name]"::"[case][bindings]"=>"[reads]","));
            // The tag rules out every different variant. In the
            // matching branch each field reads the same part.
            let other = if tags.len() == 1 {
                Tokens::default()
            } else if cx.writes {
                let mut others = Tokens::default();
                for (v, n) in tags.iter().filter(|(_, n)| n != tag) {
                    let id = Tokens::capture(v.child(K::Ident)?, self.text);
                    others.splice(&quote!(
                        [name]"::"[id]"=> |_r,_s| {
                            let _same = "[m]"::equal_tags<"[tag_ty]">(b,"[literal(*tag)]","[literal(*n)]",_,_,_);
                            _
                        },"
                    ));
                }
                others
            } else if suffix == "_word" && tags.iter().any(|(_, v)| *v < 0) {
                // The target-width complements are closed expressions.
                // Compare those by computation. Linear arithmetic treats
                // each XOR as an independent atom.
                let mut others = Tokens::default();
                for (v, n) in tags.iter().filter(|(_, n)| n != tag) {
                    let id = Tokens::capture(v.child(K::Ident)?, self.text);
                    let ignore = v.child(K::TupleType).map_or_else(Tokens::default, |t| {
                        let fields = t
                            .children()
                            .filter(|n| n.kind().is_type_node())
                            .map(|_| quote!("_"));
                        quote!("("[join(fields,quote!(","))]")")
                    });
                    others.splice(&quote!(
                        [name]"::"[id][ignore]"=> |_r, _s| {
                            let _one: @("[predicate(&b,*tag)]") = _;
                            let _two: @("[predicate(&b,*n)]") = _;
                            let _same = "[l]"::trans("[l]"::sym(_one), _two);
                            let _apart: @("[value(*tag,false)]" !== "[value(*n,false)]") = _;
                            let _bad = _apart(_same);
                            _
                        },"
                    ));
                }
                others
            } else {
                quote!("_ => prove!(_) by |g:"[g]"| g.check(),")
            };
            let same = if second.is_empty() {
                quote!("prove!(_) by |g:"[g]"| g.check()")
            } else {
                quote!("|_r,_s| {"[proofs]" prove!(_) by |g:"[g]"| g.search(names!())}")
            };
            let two = if second.is_empty() {
                Tokens::default()
            } else {
                quote!("("[join(second.into_iter(),quote!(","))]")")
            };
            equal.splice(&quote!(
                [name]"::"[case][bindings]"=> match y {"
                [name]"::"[case][two]"=>"[same]","[other]"},"
            ));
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
        let signed = tag.text(self.text).starts_with('i');
        let min = if signed { -(1i128 << (bits - 1)) } else { 0 };
        let max = min + (1i128 << bits) - 1;
        let law = if !c_layout && tags.iter().all(|(_, n)| (min..=max).contains(n)) {
            tag_law(
                cx,
                receiver,
                (&generics, &constraints),
                tag.text(self.text),
                (min, max),
                &payloads,
                tags.iter().map(|(_, n)| *n).collect(),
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
                "[cx.meaning(receiver, &quote!("match x {"[cases]"}"))]"
                logic fn complete(b:"[list]",v:@(<Self as "[m]"::TryFromBytes>::valid(b)),_ready:@("[m]"::layout_fits<Self>())) -> @(
                    exists |x:"[l]"::Snap<Self>| <Self as "[m]"::TryFromBytes>::reads(b,x)
                ) {
                    let _see = prove!(" [reader]"::valid(b) ==> unfold!(" [reader]"::valid(b)))
                        by |g:"[g]"| g.open(names!(" [reader]"::valid)).check();
                    let _valid = _see(v);
                    let "[choice(tags.len()-1)]": @("[choices]") = _;"
                    [complete]
                "}
                logic fn sound(b:"[list]",x:"[l]"::Snap<Self>,r:@(<Self as "[read]">::reads(b,x))) -> @(<Self as "[read]">::valid(b)) {
                    let _see = prove!(" [reader]"::reads(b,x) ==> unfold!(" [reader]"::reads(b,x)))
                        by |g:"[g]"| g.open(names!(" [reader]"::reads)).check();
                    let _result: @(unfold!(" [reader]"::reads(b,x)) ==> unfold!(" [reader]"::valid(b))) =
                        match x {"[sound]"};
                    let _opened = _result(_see(r));"
                    [open]"
                }
                logic fn one(b:"[list]",x:"[l]"::Snap<Self>,y:"[l]"::Snap<Self>,
                    p:@(<Self as "[read]">::reads(b,x)), q:@(<Self as "[read]">::reads(b,y)),
                    _fits:@("[m]"::layout_fits<Self>())) -> @(x === y) {
                    let _left = prove!(" [reader]"::reads(b,x) ==> unfold!(" [reader]"::reads(b,x)))
                        by |g:"[g]"| g.open(names!(" [reader]"::reads)).check();
                    let _right = prove!(" [reader]"::reads(b,y) ==> unfold!(" [reader]"::reads(b,y)))
                        by |g:"[g]"| g.open(names!(" [reader]"::reads)).check();
                    let _h = _left(p); let _k = _right(q);
                    let both: @(unfold!(" [reader]"::reads(b,x)) ==> unfold!(" [reader]"::reads(b,y)) ==> x === y) =
                        match x {"[equal]"};
                    both(_h, _k)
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

fn literal(n: i128) -> Tokens {
    let k = Tokens::integer(n.unsigned_abs());
    if n < 0 { quote!("-"[k]) } else { k }
}

/// The caller proves a disjunction of intervals. Inside the derive,
/// split each interval into its individual tags, so the public rule
/// never has to expose the definition of valid to proof search.
fn tag_law(
    cx: &Reader<'_>,
    receiver: &Tokens,
    (generics, constraints): (&Tokens, &Tokens),
    tag: &str,
    (min, max): (i128, i128),
    payloads: &Tokens,
    mut tags: Vec<i128>,
) -> Tokens {
    let (l, m, g) = (cx.logical, cx.mem, cx.goal);
    let law = Tokens::ident(format!("{}ValidTag", cx.prefix));
    let signed = min < 0;
    let word = tag.ends_with("size");
    let suffix = if word { "_word" } else { &tag[1..] };
    let int = Tokens::ident(tag);
    let code = Tokens::ident(format!("code{suffix}"));
    let inverse = Tokens::ident(format!("code_of_{tag}"));
    // Adjacency is in the model of the tag, so -1 and 0 belong to
    // one run. Convert to an unsigned byte code only at a leaf.
    let number = if signed {
        quote!("x.as_int()")
    } else {
        quote!("x.as_nat()")
    };
    let reader = quote!("<"[receiver]" as "[m]"::TryFromBytes>");
    let writer = quote!("<"[int]" as "[m]"::IntoBytes>::bytes(x)");
    tags.sort_unstable();
    let mut runs = Vec::new();
    for n in tags {
        match runs.last_mut() {
            Some((_, hi)) if n == *hi + 1 => *hi = n,
            _ => runs.push((n, n)),
        }
    }
    let word_max = if signed {
        i128::from(i32::MAX)
    } else {
        i128::from(u32::MAX)
    };
    let interval = |(lo, hi): (i128, i128)| {
        let n = &number;
        let a = literal(lo);
        let b = literal(hi);
        let range = match (lo, hi) {
            _ if lo == hi => quote!([n]" === "[a]),
            (0, _) if !signed => quote!([n]" < "[literal(hi+1)]),
            _ if lo == min => quote!([n]" <= "[b]),
            _ if hi == max => quote!([a]" <= "[n]),
            _ => quote!("("[a]" <= "[n]" && "[n]" <= "[b]")"),
        };
        // Expansion precedes target arithmetic. A run may reach
        // the end of a 32-bit word but not that of a 64-bit word.
        // State the shorter premise only on the former. Recover the
        // full interval before splitting its tags by linear arithmetic.
        let short = if word && lo < hi && signed && lo == i128::from(i32::MIN) {
            quote!([n]" <= "[b])
        } else if word && lo < hi && hi == word_max {
            quote!([a]" <= "[n])
        } else {
            return (range, Tokens::default());
        };
        (
            quote!("(if decide!("[m]"::USIZE_MAX === 4294967295) {"[short]"} else {"[range]"})"),
            quote!("let _bounds: @("[range]") = _;"),
        )
    };
    let leaf = |n: i128| {
        let tag_eq =
            quote!("let _tag = prove!("[number]" === "[literal(n)]") by |g:"[g]"|g.linear();");
        if !signed {
            return quote!([tag_eq]
                "let _stored: @("[m]"::"[code]"(y) === "[literal(n)]") = "
                [l]"::trans("[l]"::sym(_code), _tag); _");
        }
        // A word's modulus depends on the compilation target. Keep the
        // literal at that width when transporting the equality, then
        // reduce its encoding in the target's arithmetic.
        let (tag_eq, modulus) = if word {
            (
                quote!("let v: "[l]"::Snap<isize> = "[literal(n)]";"
                    "let _tag = prove!("[number]" === v.as_int()) by |g:"[g]"|g.linear();"),
                quote!("("[m]"::USIZE_MAX / 2 + 1) + ("[m]"::USIZE_MAX / 2 + 1)"),
            )
        } else {
            (tag_eq, Tokens::integer((max - min + 1) as u128))
        };
        let convert = quote!([tag_eq]
            "let _bits = "[l]"::congr(_tag, |i:"[l]"::Int| "[l]"::integer_bits("[modulus]",i));"
            "let _decoded = "[l]"::trans("[l]"::sym(_code), _bits);");
        if word {
            let bits = if n < 0 {
                quote!("("[m]"::USIZE_MAX ^ "[Tokens::integer(n.unsigned_abs()-1)]")")
            } else {
                literal(n)
            };
            quote!([convert]"let _stored: @("[m]"::"[code]"(y) === "[bits]") = _; _")
        } else {
            quote!([convert]"_")
        }
    };
    let mut proof = Tokens::default();
    // The premise associates to the left. Split off its rightmost
    // run first. Each negative branch can then rule out exactly one
    // side of a disjunction (logic.hole.ruled-out).
    for (i, &(lo, hi)) in runs.iter().enumerate() {
        let mut inside = leaf(hi);
        for n in (lo..hi).rev() {
            inside =
                quote!("if decide!("[number]" < "[literal(n+1)]") {"[leaf(n)]"} else {"[inside]"}");
        }
        let (cond, bounds) = interval((lo, hi));
        let inside = quote!([bounds][inside]);
        if i != 0 {
            proof = quote!("if decide!("[cond]") {"[inside]"} else {"[proof]"}");
        } else if runs.len() > 1 {
            proof = quote!("let _first: @("[cond]") = _;"[inside]);
        } else {
            proof = inside;
        }
    }
    let range = join(runs.iter().map(|&r| interval(r).0), quote!("||"));
    let hypothesis = if runs == [(min, max)] {
        quote!("let _h = prove!("[range]");")
    } else {
        Tokens::default()
    };
    let premise = if runs == [(min, max)] {
        Tokens::default()
    } else {
        quote!(", _h: @("[range]")")
    };
    quote!(
        "logic fn "[law][generics]"(x:"[l]"::Snap<"[int]">"[payloads][premise]") -> @("[reader]"::valid("[writer]")) "[constraints]" {"
            [hypothesis]
            "let _length = "[m]"::bytes_len<"[int]">(x);
            let y:"[l]"::List<"[l]"::Snap<u8>> = "[writer]";
            let _code = "[m]"::"[inverse]"(x);
            let _tags: @(unfold!(" [reader]"::valid(y))) = {"[proof]"};
            prove!(_) by |g:"[g]"| g.open(names!(" [reader]"::valid)).check()
        }"
    )
}
