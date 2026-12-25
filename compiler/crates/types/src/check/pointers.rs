//! The contract of a function pointer type (`fn.pointer`): the entries of
//! its `needs` and `gives` where an address is taken and where a call goes
//! through a pointer.
use super::*;

/// The parts of a function pointer type's list.
#[derive(Default)]
pub(super) struct Contract {
    pub(super) params: Vec<Ty>,
    pub(super) needs: Vec<Ty>,
    pub(super) gives: Vec<Ty>,
}

impl<'r> Fcx<'_, 'r> {
    pub(super) fn pointer_contract(&self, list: List) -> Contract {
        let mut out = Contract::default();
        for &t in self.tys.list(list) {
            match self.tys.kind(t) {
                Kind::Entry(t, false) => out.needs.push(t),
                Kind::Entry(t, true) => out.gives.push(t),
                _ => out.params.push(t),
            }
        }
        out
    }

    /// What the pointer type of the call `e` needs and gives; `None` where
    /// `e` is no call through a pointer.
    fn contract_of_call(&self, e: Node<'r>) -> Option<Contract> {
        let (_, list) = self.pointer_calls.iter().rev().find(|c| c.0 == e.index())?;
        Some(self.pointer_contract(*list))
    }

    pub(super) fn needs_of_pointer(&self, e: Node<'r>) -> Option<Vec<Ty>> {
        self.contract_of_call(e).map(|c| c.needs)
    }

    pub(super) fn given_by_pointer(&self, e: Node<'r>) -> Option<Vec<Ty>> {
        self.contract_of_call(e).map(|c| c.gives)
    }

    /// The mode and the type of a parameter or an entry of a pointer type.
    pub(super) fn lent(&self, t: Ty) -> (Mode, Ty) {
        match self.kind(t) {
            Kind::Lent(t, true) => (Mode::Mut, t),
            Kind::Lent(t, false) => (Mode::Shr, t),
            _ => (Mode::Val, t),
        }
    }

    /// Why the contract of the function `f` cannot be said by a pointer
    /// type, whose parameters and `needs` entries have no names.
    pub(super) fn unsaid_contract(&self, f: &FnSig, decl: Node<'r>) -> Option<String> {
        let text = self.cx.reader.text(f.file);
        let mut names: Vec<(u32, &str, &str)> = (f.params.iter())
            .map(|p| (p.decl, "parameter", p.name.as_str()))
            .collect();
        for entry in crate::items::contract_entries(decl, K::Needs) {
            if let Some(name) = entry.child(K::Ident) {
                names.push((name.index(), "entry", name.text(text)));
            }
        }
        for (clause, verb) in [(K::Needs, "needs"), (K::Gives, "gives")] {
            for entry in crate::items::contract_entries(decl, clause) {
                if entry.child(K::If).is_some() {
                    return Some(format!("{verb} an entry with a condition"));
                }
                let mut inside = vec![entry];
                while let Some(n) = inside.pop() {
                    if let Some(Def::Local(l)) = self.cx.reader.def(f.file, n.index())
                        && let Some((_, what, name)) = names.iter().find(|(d, ..)| *d == l.decl)
                    {
                        return Some(format!("{verb} an entry that mentions the {what} `{name}`"));
                    }
                    inside.extend(n.children());
                }
            }
        }
        None
    }

    /// The entries of `f`, as its pointer type lists them.
    pub(super) fn contract_parts(&mut self, f: &FnSig, decl: Node<'r>, targs: &[Ty]) -> Vec<Ty> {
        let mut out = Vec::new();
        for (clause, gives) in [(K::Needs, false), (K::Gives, true)] {
            for entry in crate::items::contract_entries(decl, clause) {
                let typed = f.contract_tys.iter().find(|e| e.node == entry.index());
                let ty = match typed {
                    Some(e) => {
                        let ty = self.tys.subst(e.ty, targs);
                        match e.mode {
                            Mode::Val => ty,
                            Mode::Shr => self.mk(Kind::Lent(ty, false)),
                            Mode::Mut => self.mk(Kind::Lent(ty, true)),
                        }
                    }
                    None => self.mk(Kind::Proof),
                };
                out.push(self.mk(Kind::Entry(ty, gives)));
            }
        }
        out
    }

    /// Report that the function `f`, whose address has the type `own`, has
    /// other entries than the pointer type `expected`. False where the two
    /// have as many, and what differs is a type.
    pub(super) fn other_contract(&mut self, at: Span, f: &FnSig, own: Ty, expected: Ty) -> bool {
        let expected = self.shallow(expected);
        let (Kind::FnPtr(a, ..), Kind::FnPtr(b, ..)) = (self.kind(own), self.kind(expected)) else {
            return false;
        };
        let (a, b) = (self.pointer_contract(a), self.pointer_contract(b));
        let (verb, ours, theirs) = if a.needs.len() != b.needs.len() {
            ("needs", a.needs, b.needs)
        } else if a.gives.len() != b.gives.len() {
            ("gives", a.gives, b.gives)
        } else {
            return false;
        };
        let mut said = |list: Vec<Ty>| match list.is_empty() {
            true => "nothing".to_owned(),
            false => {
                let shown: Vec<_> = list.into_iter().map(|t| self.show(t)).collect();
                format!("`{}`", shown.join(", "))
            }
        };
        let (ours, theirs) = (said(ours), said(theirs));
        let (own, expected) = (self.show(own), self.show(expected));
        let d = Diagnostic::new(
            codes::MISMATCH,
            format!(
                "`{}` {verb} {ours}, and a pointer of type `{expected}` {verb} {theirs}",
                f.name
            ),
            at,
            format!("its address has the type `{own}`"),
        )
        .note("a function pointer type lists the `needs` and `gives` of the function, and nothing converts between two that differ")
        .help(format!("write the pointer type as `{own}`"));
        let d = self.point(d, f.file, f.name_span, "declared here".to_string());
        self.report(d);
        true
    }

    /// A closure gives the address of a function with no contract
    /// (`fn.pointer.from`).
    pub(super) fn closure_as_pointer(&mut self, n: Node<'r>, list: List, expected: Ty) {
        let contract = self.pointer_contract(list);
        if contract.needs.is_empty() && contract.gives.is_empty() {
            return;
        }
        let shown = self.show(expected);
        self.report(
            Diagnostic::new(
                codes::FN_POINTER,
                format!("a closure has no `needs` or `gives`, and `{shown}` has"),
                n.span(),
                "a closure where a pointer with entries is expected",
            )
            .help("declare a function with these entries, and pass its name"),
        );
    }

    /// The entries that `# (..)` passes to the call `call` through a
    /// pointer named `name`, whose type needs `needs`.
    pub(super) fn check_pointer_entries(&mut self, n: Node<'r>, name: &str, needs: &[Ty]) {
        if let Some(named) = n.child(K::NamedPerms) {
            self.report(
                Diagnostic::new(
                    codes::NO_ENTRY,
                    format!("the entries of the function pointer `{name}` have no names"),
                    named.span(),
                    "passed by name here",
                )
                .help("pass them in order, as in `f(x) # (a, b)`"),
            );
            return;
        }
        let Some(list) = n.child(K::Args) else { return };
        let given = exprs(list);
        if given.len() != needs.len() {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "`{name}` needs {}, and {} {} given",
                    match needs.len() {
                        0 => "no entry".to_owned(),
                        1 => "1 entry".to_owned(),
                        n => format!("{n} entries"),
                    },
                    given.len(),
                    if given.len() == 1 { "is" } else { "are" }
                ),
                list.span(),
                format!("{} given", given.len()),
            ));
            return;
        }
        for (&arg, &need) in given.iter().zip(needs) {
            if arg.kind() == K::Hole {
                continue;
            }
            let (mode, ty) = self.lent(need);
            self.check_parameter_argument(arg, name, ("", mode, ty, n.span(), self.file));
        }
    }

    /// `let y # (a, b) = p(x);` where `p` is a pointer whose type gives
    /// `gives`.
    pub(super) fn bind_pointer_outputs(&mut self, list: Node<'r>, name: &str, gives: &[Ty]) {
        if let Some(named) = list.child(K::NamedPerms) {
            self.report(
                Diagnostic::new(
                    codes::NO_ENTRY,
                    format!("the entries of the function pointer `{name}` have no names"),
                    named.span(),
                    "bound by name here",
                )
                .help("bind them in order, as in `let y # (a, b) = f(x);`"),
            );
            return;
        }
        let names: Vec<_> = (list.children())
            .filter(|n| matches!(n.kind(), K::Ident | K::Underscore))
            .collect();
        if names.len() > gives.len() {
            self.extra_output_names(list, &format!("`{name}`"), names.len(), gives.len());
        }
        for (name, &ty) in names.into_iter().zip(gives) {
            if name.kind() != K::Ident {
                continue;
            }
            let (_, ty) = self.lent(ty);
            self.bind(name, ty, false, Mode::Val);
            if let Some(local) = self.locals.get_mut(&name.index())
                && ty != self.common.unit
                && self.tys.kind(ty) != Kind::Proof
            {
                local.origin = Origin::ContractPermission;
            }
        }
    }

    /// Every entry of a pointer type is `Fungible`, as those of a function
    /// are (`fn.contract.find`): asked where a call goes through one.
    pub(super) fn pointer_entries_fungible(&mut self) {
        let Some(interface) = self.cx.reader.std().lang_item("fungible") else {
            return;
        };
        for (at, list) in std::mem::take(&mut self.pointer_calls) {
            let list = self.pointer_contract(list);
            for entry in list.needs.into_iter().chain(list.gives) {
                let (_, ty) = self.lent(entry);
                let receiver = self.final_type(ty);
                if self.unsaid(receiver) || self.kind(receiver) == Kind::Proof {
                    continue;
                }
                let goal = TraitApplication {
                    interface,
                    receiver,
                    arguments: vec![],
                };
                if crate::founded::requirement_in(
                    &self.cx.reader,
                    self.cx.sigs,
                    &mut self.tys,
                    &self.f,
                    &goal,
                ) {
                    continue;
                }
                let shown = self.show(receiver);
                let span = self.cx.reader.node(self.file, at).span();
                self.report(
                    Diagnostic::new(
                        codes::NOT_FUNGIBLE,
                        format!("`{shown}` is not `Fungible`"),
                        span,
                        "the pointer called here has an entry of this type, and values of it cannot be selected by type alone",
                    )
                    .help("make it an ordinary parameter or result of the pointer type"),
                );
            }
        }
    }
}
