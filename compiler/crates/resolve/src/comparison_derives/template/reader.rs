mod complete;
mod guard;

use super::{Declaration, K, Tokens, fields, join, quote};

/// The parameters of the derived implementation and its law use the
/// same field order. Each byte range denotes a part of the original
/// slice. Padding is never an input to a field's reader.
pub(crate) struct Reader<'a> {
    pub writes: bool,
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
    read_offset: Tokens,
    width: Tokens,
    tail: bool,
    projection: Tokens,
}

fn field_size(parts: &[Field]) -> Tokens {
    join(parts.iter().map(|f| quote!([f.width])), quote!("+"))
}

impl Reader<'_> {
    pub(super) fn meaning(&self, receiver: &Tokens, proof: &Tokens) -> Tokens {
        let (l, m, g) = (self.logical, self.mem, self.goal);
        let repr = quote!("<"[receiver]" as "[m]"::ByteRepresentation>::represents");
        let read = quote!("<Self as "[m]"::TryFromBytes>::reads");
        let represents = quote!("<Self as "[m]"::ByteRepresentation>::represents");
        let law = if self.writes {
            quote!([proof])
        } else {
            quote!("prove!(_) by |g:"[g]"| g.open(names!("[repr]")).check()")
        };
        quote!("logic fn meaning(b:"[l]"::List<"[l]"::Snap<u8>>,x:"[l]"::Snap<Self>) -> @("[read]"(b,x) <==> "[represents]"(b,x)) {"[law]"}")
    }

    /// The writer joins a field to the bytes of all later fields.
    /// The reader checks the same split, including empty fields.
    fn record_meaning(
        &self,
        receiver: &Tokens,
        parts: &[Field],
        reads: &Tokens,
        fits: &Tokens,
        generic_repeat: bool,
    ) -> Tokens {
        if !self.writes {
            return self.meaning(receiver, &Tokens::default());
        }
        let (l, m, g) = (self.logical, self.mem, self.goal);
        let repr = quote!("<"[receiver]" as "[m]"::ByteRepresentation>::represents");
        let read = quote!("<"[receiver]" as "[m]"::TryFromBytes>::reads");
        let bytes = quote!("<"[receiver]" as "[m]"::IntoBytes>::bytes");
        let close =
            quote!("prove!(_) by |g:"[g]"| g.open(names!("[repr]","[read]","[bytes]")).check()");
        if parts.is_empty() {
            return self.meaning(receiver,&quote!("let _empty: @("[fits]" ==> b === "[l]"::List::Nil) = |_fit| "[l]"::len_zero(b,_);"[close]));
        }
        if parts.last().is_some_and(|f| f.tail) {
            let Field { ty, name, .. } = &parts[parts.len() - 1];
            return self.meaning(receiver,&quote!(
                "let _p: @("[reads]" ==> ("[fits]" && b === <"[ty]" as "[m]"::IntoBytes>::bytes(x."[name]"))) = |_r| {
                    let _meaning = <"[ty]" as "[m]"::TryFromBytes>::meaning(b,x."[name]");
                    let _out = <"[ty]" as "[m]"::IntoBytes>::representation_bytes(b,x."[name]",_);
                    _
                };
                let _q: @("[fits]" && b === <"[ty]" as "[m]"::IntoBytes>::bytes(x."[name]") ==> ("[reads]")) = |_h| {
                    let e: @(b === <"[ty]" as "[m]"::IntoBytes>::bytes(x."[name]")) = _;
                    let ok = "[l]"::subst(e,|bs:"[l]"::List<"[l]"::Snap<u8>>| "[m]"::fits<"[ty]">("[l]"::len(bs)),_);
                    let _image = <"[ty]" as "[m]"::IntoBytes>::encode(x."[name]",ok);
                    let _meaning = <"[ty]" as "[m]"::TryFromBytes>::meaning(<"[ty]" as "[m]"::IntoBytes>::bytes(x."[name]"),x."[name]");
                    "[l]"::subst("[l]"::sym(e),|bs:"[l]"::List<"[l]"::Snap<u8>>| <"[ty]" as "[m]"::TryFromBytes>::reads(bs,x."[name]"),_)
                };"
                [close]
            ));
        }
        let mut facts = Tokens::default();
        let mut lengths = Tokens::default();
        let mut tail = Tokens::default();
        for (i, f) in parts.iter().enumerate().rev() {
            let Field {
                ty,
                read_offset: offset,
                name,
                ..
            } = f;
            let step = Tokens::ident(format!("_split{i}"));
            let field = quote!("<"[ty]" as "[m]"::IntoBytes>::bytes(x."[name]")");
            let count = Tokens::ident(format!("_count{i}"));
            lengths.splice(
                &quote!("let "[count]" = <"[ty]" as "[m]"::IntoBytes>::bytes_count(x."[name]");"),
            );
            if tail.is_empty() {
                facts.splice(&quote!("let "[step]" = "[m]"::read_suffix<"[ty]">(b,"[offset]",x."[name]",_);"));
                tail = field;
            } else {
                let next = &parts[i + 1].read_offset;
                let behind = Tokens::ident(format!("_split{}", i + 1));
                let head = Tokens::ident(format!("_head{i}"));
                facts.splice(&quote!("let "[head]" = "[m]"::next_field<"[ty]">(b,"[offset]","[next]",x."[name]","[tail]",_,_);
                    let "[step]" = "[m]"::join_reads("[head]","[behind]");"));
                let joined = Tokens::ident(format!("_joined{i}"));
                lengths.splice(&quote!("let "[joined]" = "[l]"::len_append("[field]","[tail]");"));
                tail = quote!([l]"::append("[field]","[tail]")");
            }
        }
        let first = &parts[0].read_offset;
        let size = quote!([m]"::layout_size<"[receiver]">()");
        let proof = quote!([facts][m]"::start_reads(b,"[first]","[tail]",_,_split0)");
        let steps = if parts.len() == 1 {
            quote!("let _parts: @("[fits]" ==> (b === "[tail]" <==> ("[reads]"))) = |_fit| {"[proof]"};
                    let _all = "[m]"::record_one(b,"[tail]","[size]",_parts);")
        } else {
            let total = field_size(parts);
            let shape = if generic_repeat {
                let n = Tokens::integer(parts.len() as u128);
                let ty = &parts[0].ty;
                quote!("let _shape: @("[size]" === 0 || "[size]" === "[total]") = if decide!("[size]" === 0) { _ } else {
                    let _product = "[m]"::nonempty_array<"[ty]","[n]">(_); _
                };")
            } else {
                quote!("let _shape: @("[size]" === 0 || "[size]" === "[total]") = _;")
            };
            quote!([lengths][shape]
                "let _count: @("[l]"::len("[tail]") === "[total]") = prove!(_) by |g:"[g]"| g.substitute().check();
                let _parts: @("[fits]" ==> "[size]" === "[total]" ==> (b === "[tail]" <==> ("[reads]"))) = |_fit, _full| {"[proof]"};
                let _all = "[m]"::record_reads(b,"[tail]","[size]","[total]",_count,_shape,_parts);")
        };
        self.meaning(receiver, &quote!([steps][close]))
    }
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
        // Equal stored fields in a C record occupy consecutive strides.
        // Use the array form in reads, including when a parent has no
        // layout but the field type is itself syntactically generic.
        let repeated =
            cx.writes && self.generic() && self.joins_fields() && self.uniform_field().is_some();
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
                let projection = guard::projection(t.text(self.text));
                let read_offset = if repeated {
                    let index = Tokens::integer(i as u128);
                    quote!([index]" * "[width])
                } else {
                    quote!([offset])
                };
                Some(Field {
                    read_offset,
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

        let read_input = |f: &Field| {
            if f.tail {
                quote!([b])
            } else {
                quote!([m]"::part("[b]","[f.read_offset]","[f.width]")")
            }
        };
        let read_fields = |x: &Tokens| {
            parts
                .iter()
                .rev()
                .map(|f| {
                    let Field { ty, name, .. } = f;
                    quote!("<"[ty]" as "[read]">::reads("[read_input(f)]","[x]"."[name]")")
                })
                .reduce(|tail, head| quote!([head]" && ("[tail]")"))
                .unwrap_or_else(|| quote!("0 === 0"))
        };
        let joined = cx.writes && parts.len() > 1 && !unsized_tail;
        let single = cx.writes && parts.len() == 1;
        let generic_repeat = repeated && joined;
        let guard = if joined {
            quote!([m]"::layout_size<"[receiver]">() === "[field_size(&parts)])
        } else {
            quote!([repr])
        };
        let reads = read_fields(&quote!("x"));
        // A read determines each stored field. Open both hypotheses
        // at the layout bound, then eliminate the two records so that
        // equality of their components determines the snapshots. Proof
        // fields are irrelevant and never read from the byte stream.
        let mut equal = Tokens::default();
        if !parts.is_empty() {
            if generic_repeat {
                let ty = &parts[0].ty;
                let n = Tokens::integer(parts.len() as u128);
                equal.splice(&quote!("let _array = "[m]"::array_size<"[ty]","[n]">(_);"));
            }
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
                if !unsized_tail && !single {
                    let (at, fields) = (var("at"), var("fields"));
                    equal.splice(&quote!(
                        "let "[at]": @("[guard]" ==> ("[read_fields(&x)]")) = _;"
                        "let "[fields]" = "[at]"(_);"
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
                    "let "[eq]" = "[m]"::reads_one<"[ty]">("[read_input(f)]",x."[name]",y."[name]",_,_,_);"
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
        // A plain record's test and its logical condition have the same
        // left-associated shape. Name each prefix once and compose its
        // proof with that of the next field. This keeps the generated
        // text linear and avoids searching for each prefix again.
        let combine = parts.len() > 1 && !guarded.present() && !unsized_tail;
        let mut prefix = Tokens::default();
        let mut checked = Tokens::default();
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
            if i == 0 {
                result = yes;
                if combine {
                    prefix = valid(&xs, f);
                    checked = known;
                }
            } else if combine {
                let clause = valid(&xs, f);
                let fields = Tokens::ident(format!("_fields{i}"));
                let both = Tokens::ident(format!("_both{i}"));
                let proof = Tokens::ident(format!("_joined{i}"));
                checks.splice(&quote!("let "[both]" = "[m]"::both("[result]","[yes]");"));
                proof_steps.splice(&quote!(
                    "let "[fields]": Prop = "[prefix]" && "[clause]";"
                    "let "[proof]" = "[m]"::conjoin("[prefix]","[clause]","[result]","[yes]","[both]","[checked]","[known]",_);"
                ));
                prefix = fields;
                checked = proof;
                result = both;
            } else {
                result = quote!([m]"::both("[result]","[yes]")");
            }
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
        let read_body = if joined {
            quote!([fits]" && ("[guard]" ==> ("[reads]"))")
        } else if single && !unsized_tail {
            quote!([fits]" && ("[reads]")")
        } else {
            body(&reads)
        };
        // Reduce a read to the corresponding read of each field.
        // This implication does not require a layout premise. Only
        // the obligations for a representable record need the fields.
        let mut valid_fields = Tokens::default();
        if !unsized_tail && !single && !parts.is_empty() {
            if generic_repeat {
                let ty = &parts[0].ty;
                let n = Tokens::integer(parts.len() as u128);
                valid_fields.splice(&quote!("let _array = "[m]"::array_size<"[ty]","[n]">(_);"));
            }
            valid_fields.splice(&quote!(
                "let _at: @("[guard]" ==> ("[reads]")) = _;"
                "let _fields = _at(_);"
            ));
        }
        for (i, f) in parts.iter().enumerate() {
            let known = Tokens::ident(format!("_valid{i}"));
            // Transporting a dependent guard to any other reading uses
            // reads_one. Supply the same layout facts as check does.
            if guarded.present() {
                valid_fields.splice(&bounds(i, f));
            }
            valid_fields.splice(&quote!(
                "let "[known]" = "[m]"::reads_valid<"[f.ty]">("[read_input(f)]",x."[f.name]",_);"
            ));
            if generic_repeat {
                // The round trip indexes equal fields by stride. The
                // external validity law uses the declared field offset.
                let offset = Tokens::ident(format!("_offset{i}"));
                let actual = Tokens::ident(format!("_actual{i}"));
                let proof = if i == 0 {
                    quote!([l]"::sym("[l]"::zero_mul("[f.width]"))")
                } else {
                    quote!("prove!(_) by "[cx.check])
                };
                valid_fields.splice(&quote!(
                    "let "[offset]": @("[f.offset]" === "[f.read_offset]") = "[proof]";"
                    "let "[actual]" = "[l]"::subst("[l]"::sym("[offset]"),"
                    "|j:Nat| <"[f.ty]" as "[read]">::valid("[m]"::part(b,j,"[f.width]")),"[known]");"
                ));
            }
        }
        for (i, f) in self
            .decl
            .child(K::FieldList)
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|n| n.proof_annotation().is_some())
            .enumerate()
        {
            let Some(id) = f.child(K::Ident) else {
                continue;
            };
            let name = Tokens::capture(id, self.text);
            let h = Tokens::ident(format!("_evidence{i}"));
            valid_fields.splice(&quote!("let "[h]" = x."[name]";"));
        }
        valid_fields.splice(&guarded.read_guards());
        let prove_fields = if unsized_tail {
            valid_fields
        } else {
            quote!("let _all: @("[repr]" ==> ("[values]")) = |_range| {"[valid_fields]" _ };")
        };
        let sound = quote!(
            "logic fn sound(b:"[list]",x:"[l]"::Snap<Self>,r:@(<Self as "[read]">::reads(b,x))) -> @(<Self as "[read]">::valid(b)) {
                let _see = prove!(" [reader]"::reads(b,x) ==> unfold!(" [reader]"::reads(b,x))) by |g:"[g]"| g.open(names!(" [reader]"::reads)).check();
                let _seen = _see(r);"
                [prove_fields]
                "let _opened: @(unfold!(" [reader]"::valid(b))) = _;"
                [open]"
            }"
        );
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
            let proof = if combine {
                quote!(
                    "let _len = prove!(" [known(&xs)]");"
                    [m]"::checked_record("[known(&xs)]","[repr]","[prefix]",yes,_len,_range,"[checked]")"
                )
            } else {
                let length_proof = if unsized_tail {
                    Tokens::default()
                } else {
                    quote!("let _len = prove!(" [known(&xs)]");")
                };
                quote!([length_proof]"let _values = prove!(yes <==> ("[runtime]")); _")
            };
            quote!(
                    "let yes = "[result]";
                    let _opened: @("[repr]" ==> (yes <==> unfold!(" [reader]"::valid(xs)))) = |_range| {"
                        [proof_steps][proof]
                    "};
                    let _tested: @("[repr]" ==> (yes <==> "[reader]"::valid(xs))) = "[open]";
                    yes
                    "
            )
        };
        let public = cx.public;
        quote!(
            "impl"[generics][read]" for "[receiver][constraints]"{
                logic fn valid(b:"[list]") -> Prop {"[body(&values)]"}
                logic fn reads(b:"[list]", x: "[l]"::Snap<Self>) -> Prop {"[read_body]"}"
                [one][sound]
                [cx.complete_record(receiver, &parts, &self.witness_record(cx, &guarded), &values, bounds)]
                [cx.record_meaning(receiver, &parts, &reads, &fits, generic_repeat)]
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
