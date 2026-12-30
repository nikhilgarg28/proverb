//! Build a snapshot in the existential proof, never in the validator.
//! Only the declared ranges are read. A field in an aligned record
//! need not have a contiguous representation with the previous one.
use super::{Declaration, Field, K, Reader, Tokens, guard, join, quote};

impl Declaration<'_> {
    /// Restore erased proof fields in declaration order. All data fields
    /// already have a reading by the time the constructor is checked.
    pub(super) fn witness_record(&self, cx: &Reader<'_>, guarded: &guard::Guarded<'_>) -> Tokens {
        let list = self
            .decl
            .child(K::FieldList)
            .or_else(|| self.decl.child(K::TupleFieldList));
        let named = list.is_some_and(|l| l.kind() == K::FieldList);
        let mut data = 0;
        let mut proof = 0;
        let mut values = Vec::new();
        let mut facts = Tokens::default();
        for field in list
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|f| matches!(f.kind(), K::Field | K::TupleField))
        {
            let label = field
                .child(K::Ident)
                .filter(|_| named)
                .map(|f| quote!([Tokens::capture(f,self.text)]":"))
                .unwrap_or_default();
            let value = if field.child(K::ProofType).is_none() {
                let x = guard::numbered("stored", data);
                data += 1;
                x
            } else if guarded.present() {
                let x = guard::numbered("evidence", proof);
                facts.splice(&guarded.evidence(proof));
                proof += 1;
                x
            } else {
                // With no stored fields validity already includes the
                // proposition of each proof field.
                let x = guard::numbered("evidence", proof);
                proof += 1;
                let ty = Tokens::capture(field.child(K::ProofType).unwrap(), self.text);
                facts.splice(&quote!("let "[x]":"[ty]" = _;"));
                x
            };
            values.push(quote!([label][value]));
        }
        let ctor = Tokens::capture(self.decl.child(K::Ident).unwrap(), self.text);
        let args = join(values.into_iter(), quote!(","));
        let value = if named {
            quote!([ctor]"{"[args]"}")
        } else if list.is_some() {
            quote!([ctor]"("[args]")")
        } else {
            ctor
        };
        quote!([facts]"let _snapshot: "[cx.logical]"::Snap<Self> = "[value]";")
    }
}

impl Reader<'_> {
    /// The two directions use the same equality between the declared
    /// field offset and its index times the common stride.
    pub(super) fn stride_equality(&self, i: usize, f: &Field, name: &Tokens) -> Tokens {
        let l = self.logical;
        let proof = if i == 0 {
            quote!([l]"::sym("[l]"::zero_mul("[f.width]"))")
        } else {
            quote!("prove!(_) by "[self.check])
        };
        quote!("let "[name]": @("[f.offset]" === "[f.read_offset]") = "[proof]";")
    }

    /// Open one existential at a time. The value and its reading stay in
    /// the same branch, including for dependent proof fields.
    pub(super) fn complete_record(
        &self,
        receiver: &Tokens,
        parts: &[Field],
        make: &Tokens,
        values: &Tokens,
        bounds: impl Fn(usize, &Field) -> Tokens,
        generic_repeat: bool,
    ) -> Tokens {
        let (l, m, g) = (self.logical, self.mem, self.goal);
        let reader = quote!("<"[receiver]" as "[m]"::TryFromBytes>");
        let tail = parts.last().is_some_and(|f| f.tail);
        let mut body = quote!(
            [make]
            "let _read = prove!("[reader]"::reads(b,_snapshot)) by |g:"[g]"| g.open(names!(" [reader]"::reads)).check();
            Exists::Witness(_snapshot) @ _read"
        );
        for (i, f) in parts.iter().enumerate().rev() {
            let x = guard::numbered("stored", i);
            let h = guard::numbered("read", i);
            // Existential payloads alone do not give a projection like
            // `_stored0.as_nat()` its source type during inference.
            let value = guard::numbered("value", i);
            if f.tail {
                // Name the tail's snapshot type before opening its
                // existential. Projecting a generic slice through the
                // match binder alone loses its element dictionary.
                let ty = quote!([l]"::Snap<"[f.ty]">");
                let field = quote!("<"[f.ty]" as "[m]"::TryFromBytes>");
                let dest = quote!([l]"::Snap<Self>");
                body = quote!(
                    "let _make: @(forall |v:"[ty]"| "[field]"::reads(b,v) ==>
                        (exists |y:"[dest]"| "[reader]"::reads(b,y))) =
                        |"[value]":"[ty]"| |"[h]": @("[field]"::reads(b,"[value]"))| {
                            let "[x]":"[ty]" = "[value]"; "[body]"
                        };"
                    [m]"::map_reading<"[ty]", "[dest]">(
                        |v:"[ty]"| "[field]"::reads(b,v),
                        |y:"[dest]"| "[reader]"::reads(b,y),
                        "[field]"::complete(b,_,_), _make)"
                );
                continue;
            }
            let mut align = Tokens::default();
            let mut valid = quote!("_");
            if generic_repeat {
                let offset = guard::numbered("offset", i);
                valid = guard::numbered("actual", i);
                align = quote!(
                    [self.stride_equality(i, f, &offset)]
                    "let "[valid]" = "[l]"::subst("[offset]", |j:"[l]"::Nat|
                        <"[f.ty]" as "[m]"::TryFromBytes>::valid("[m]"::part(b,j,"[f.width]")), _);"
                );
            }
            let bytes = quote!([m]"::part(b,"[f.read_offset]","[f.width]")");
            body = quote!([bounds(i,f)][align]
                "match <"[f.ty]" as "[m]"::TryFromBytes>::complete("[bytes]","[valid]",_) {
                    Exists::Witness("[value]") @ "[h]" => {
                        let "[x]": "[l]"::Snap<"[f.ty]"> = "[value]";
                        "[body]"
                    },
                }"
            );
        }
        let mut array = Tokens::default();
        if generic_repeat {
            let n = Tokens::integer(parts.len() as u128);
            array = quote!("let _array = "[m]"::array_size<"[parts[0].ty]","[n]">(_);");
        }
        let inputs = if tail {
            Tokens::default()
        } else {
            quote!("let _at: @("[m]"::layout_fits<"[receiver]">() ==> ("[values]")) = _;
                    let _fields = _at(_ready);")
        };
        quote!(
            "logic fn complete(b:"[l]"::List<"[l]"::Snap<u8>>,v:@(<Self as "[m]"::TryFromBytes>::valid(b)),_ready:@("[m]"::layout_fits<Self>())) -> @(
                exists |x:"[l]"::Snap<Self>| <Self as "[m]"::TryFromBytes>::reads(b,x)
            ) {
                let _open = prove!(" [reader]"::valid(b) ==> unfold!(" [reader]"::valid(b)))
                    by |g:"[g]"|g.open(names!(" [reader]"::valid)).check();
                let _valid = _open(v);"
                [inputs][array][body]
            "}"
        )
    }
}
