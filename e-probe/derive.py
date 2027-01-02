from pathlib import Path
p=Path('compiler/crates/resolve/src/comparison_derives/partial.rs')
s=p.read_text()
s=s.replace('    fn add(&mut self, path:', '''    fn array(&mut self, path: &Tokens, n: &Tokens) {
        let lib = &self.library;
        self.needs.splice(&quote!("@(forall |i: Nat| i <" [n] "==> matches!(snap!(self)." [path] "[i]," [lib] "::partial::Slot::Init(_))),"));
        self.empty.splice(&quote!("@(forall |i: Nat| i <" [n] "==> snap!(p)." [path] "[i] ===" [lib] "::partial::Slot::Uninit),"));
        self.filled.splice(&quote!(", @(forall |i: Nat| i <" [n] "==> snap!(self)." [path] "[i] ===" [lib] "::partial::Slot::Init(snap!(v)." [path] "[i]))"));
        self.proofs.splice(&quote!(", _"));
        self.count += 1;
    }

    fn add(&mut self, path:''')
s=s.replace('            leaves.add(&leaf);\n            let lib = &leaves.library;\n            quote!([lib] "::partial::Slot::Uninit")','''            if ty.kind() == K::ArrayType {
                let n = Tokens::capture(ty.children().filter(|c| !c.is_token()).nth(1)?, &input);
                leaves.array(&leaf, &n);
                let lib = &leaves.library;
                quote!("[" [lib] "::partial::Slot::Uninit;" [n] "]")
            } else {
                leaves.add(&leaf);
                let lib = &leaves.library;
                quote!([lib] "::partial::Slot::Uninit")
            }''')
s=s.replace('    let mut full_fields =', '''    let mut opens = Tokens::default();
    let mut returns = Tokens::default();
    let mut full_fields =''')
s=s.replace('        } else {\n            slot = quote!', '''        } else if ty.kind() == K::ArrayType {
            let mut children = ty.children().filter(|c| !c.is_token());
            let elem = Tokens::capture(children.next()?, input);
            let n = Tokens::capture(children.next()?, input);
            let params = quote!("<" [elem] "," [n] ">");
            let partial = quote!([lib] "::partial");
            slot = quote!("[" [partial] "::Slot<" [elem] ">;" [n] "]");
            image = quote!([partial] "::internal_opened" [params] "(v." [field] ")");
            leaves.array(&field, &n);
            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ": [" [partial] "::Slot::Uninit;" [n] "],"));
            nothing.splice(&quote!([field] ": [" [partial] "::Slot::Uninit;" [n] "],"));
            full.splice(&quote!("(forall |i: Nat| i <" [n] "==> matches!(p." [field] "[i]," [partial] "::Slot::Init(_)))"));
            opened.splice(&quote!([field] ":" [image] ","));
            value.splice(&quote!([field] ":" [partial] "::slot_values" [params] "(p." [field] ", _),"));
            opens.splice(&quote!("let" [part] "=" [partial] "::internal_array_opens" [params] "(v." [field] ");"));
            returns.splice(&quote!("let" [part] "=" [partial] "::internal_array_returns" [params] "(v." [field] ");"));
            close_args.splice(&quote!([partial] "::internal_array_closes" [params] "(p." [field] ", _),"));
            equations.splice(&quote!([evidence] ": @(" [image] "=== p." [field] "),"));
            forward = quote!([lib] "::logical::sym(" [evidence] ")");
            moves.splice(&quote!("let" [part] "# (" [evidence] ") = self." [field] ".finish();"));
        } else {
            slot = quote!''')
s=s.replace('Self::full(Self::opened(v))) { _ }"', 'Self::full(Self::opened(v))) {" [opens] "_ }"').replace('Self::opens(v)) === v) { _ }"', 'Self::opens(v)) === v) {" [returns] "_ }"')
s=s.replace('            moves.splice(&quote!("let" [part] "# (" [evidence] ") = self." [field] ".finish();"));','''            let point = Tokens::ident(format!("point{}", parts.len()));
            moves.splice(&quote!("let" [part] "# (" [point] ") = self." [field] ".finish();"
                "let" [evidence] "=" [partial] "::internal_array_image" [params] "(p." [field] ",snap!(" [part] ")," [point] ");"));''')
p.write_text(s)
