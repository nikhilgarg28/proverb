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
    /// Open one existential at a time. The value and its reading stay in
    /// the same branch, including for dependent proof fields.
    pub(super) fn complete_record(
        &self,
        receiver: &Tokens,
        parts: &[Field],
        make: &Tokens,
        values: &Tokens,
        bounds: impl Fn(usize, &Field) -> Tokens,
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
            let bytes = if f.tail {
                quote!("b")
            } else {
                quote!([m]"::part(b,"[f.offset]","[f.width]")")
            };
            let x = guard::numbered("stored", i);
            let h = guard::numbered("read", i);
            // Existential payloads alone do not give a projection like
            // `_stored0.as_nat()` its source type during inference.
            let value = guard::numbered("value", i);
            body = quote!([bounds(i,f)]
                "match <"[f.ty]" as "[m]"::TryFromBytes>::complete("[bytes]",_,_) {
                    Exists::Witness("[value]") @ "[h]" => {
                        let "[x]": "[l]"::Snap<"[f.ty]"> = "[value]";
                        "[body]"
                    },
                }"
            );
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
                [inputs][body]
            "}"
        )
    }
}
