//! What a caller outside checked code promises when it calls a defined
//! `extern fn` (`foreign.caller`). The signature decides it. The generated
//! header and the trust report say it in the same words (`foreign.report`).
use proverb_erase::Promise;
use proverb_resolve::{ItemId, Resolved};
use proverb_types::{FnSig, Kind, Mode, Sigs, Ty, ViewNames};

pub(super) struct Promises<'a> {
    pub resolved: &'a Resolved,
    pub sigs: &'a Sigs,
    pub names: &'a ViewNames<'a>,
}

impl Promises<'_> {
    fn is(&self, id: ItemId, lang: &str) -> bool {
        self.resolved.world.is_lang(id, lang)
    }

    /// The first type argument of `ty`, if `ty` is the type called `lang`.
    fn held(&self, ty: Ty, lang: &str) -> Option<Ty> {
        match self.sigs.interner.global_kind(ty) {
            Kind::Adt(id, args) if self.is(id, lang) => {
                self.sigs.interner.global_list(args).first().copied()
            }
            _ => None,
        }
    }

    fn owner(&self, ty: Ty) -> Option<&'static str> {
        let Kind::Adt(id, _) = self.sigs.interner.global_kind(ty) else {
            return None;
        };
        if Some(id) == self.sigs.box_adt {
            Some(
                "was given out by this library and not given back since; the caller does not use it afterwards",
            )
        } else if Some(id) == self.sigs.foreign_adt {
            Some("points to a live object that the caller hands over and does not use afterwards")
        } else {
            None
        }
    }

    /// What is asked of an argument passed by value, where its C type admits
    /// more than its own values.
    fn value(&self, ty: Ty) -> Option<String> {
        if let Some(held) = self.held(ty, "option") {
            return self.value(held).map(|says| format!("is null, or {says}"));
        }
        if let Some(says) = self.owner(ty) {
            return Some(says.into());
        }
        match self.sigs.interner.global_kind(ty) {
            Kind::Char => Some("is a Unicode scalar value".into()),
            Kind::FnPtr(..) => Some(
                "is a function of this C type, which changes only what it is lent to change, keeps no pointer to it, waits for nothing, and returns".into(),
            ),
            Kind::Adt(id, _) => {
                let d = self.sigs.adts.get(&id)?;
                if d.tag.is_some() {
                    return Some(if self.names.tag(ty).is_some() {
                        "is one of the values of its enum".into()
                    } else {
                        "has a tag of its enum, and a valid payload for it".into()
                    });
                }
                let partial = d.fields.iter().any(|f| self.value(f.ty).is_some());
                partial.then(|| "has a valid value in each field".into())
            }
            _ => None,
        }
    }

    fn lent(&self, mode: Mode, ty: Ty) -> String {
        let what = match self.sigs.interner.global_kind(ty) {
            Kind::Slice(_) => "points to as many valid values as its length says",
            Kind::Str => "points to as many bytes of valid UTF-8 as its length says",
            _ if self.names.c_text(ty) => "points to a text that ends with a zero byte",
            Kind::Adt(id, _) if let Some(d) = self.sigs.adts.get(&id) => {
                if d.foreign_object {
                    "points to a live object"
                } else if d.foreign {
                    "points to a valid value"
                } else {
                    "points to a live object that this library gave out"
                }
            }
            _ => "points to a valid value",
        };
        // a library may order its own changes (`foreign.frame.shared`)
        let library = match self.sigs.interner.global_kind(ty) {
            Kind::Adt(id, _) if !self.names.c_text(ty) => {
                self.sigs.adts.get(&id).is_some_and(|d| d.foreign_object)
            }
            _ => false,
        };
        let kept = match (mode, library) {
            (Mode::Mut, false) => "nothing else reads or writes it",
            (Mode::Mut, true) => "nothing else but its own library reads or writes it",
            (_, false) => "nothing writes to it",
            (_, true) => "nothing but its own library writes to it",
        };
        format!("{what}; {kept} during the call")
    }

    /// What the call may do with a root, or the permission that a callback
    /// has from the function that calls it (`foreign.caller`, 4).
    fn right(&self, mode: Mode, ty: Ty, written: &str) -> String {
        let when = if mode == Mode::Val {
            "during the call and at any time after it"
        } else {
            "during the call"
        };
        let root = [
            ("root.abort", "The program may be ended"),
            ("root.heap", "Memory may be allocated and freed"),
            ("root.globals", "The library's global variables may be used"),
            ("suspend", "The thread may wait"),
        ];
        if let Kind::Adt(id, _) = self.sigs.interner.global_kind(ty)
            && self.is(id, "current")
        {
            // `foreign.caller`, 5: the thread ids of the signature are its own
            return "A thread id that the function names is that of the thread that makes the call: what was given out for it is used on that thread only.".into();
        }
        if let Kind::Adt(id, _) = self.sigs.interner.global_kind(ty)
            && let Some((_, may)) = root.iter().find(|(lang, _)| self.is(id, lang))
        {
            return format!("{may} {when}.");
        }
        let alone = if mode == Mode::Mut {
            ", and nothing else uses what it stands for during the call"
        } else {
            ""
        };
        format!("The function that makes the call has the permission `{written}`{alone}.")
    }

    pub fn of(&self, f: &FnSig) -> Vec<Promise> {
        let receiver = f.receiver.and_then(|(mode, _)| {
            let owner = &self.sigs.impls[f.owner?.0 as usize];
            Some((mode, owner.self_ty))
        });
        let params: Vec<_> = receiver
            .into_iter()
            .chain(f.params.iter().map(|p| (p.mode, p.ty)))
            .collect();
        let mut out = vec![];
        for (at, &(mode, ty)) in params.iter().enumerate() {
            let says = match mode {
                Mode::Val => self.value(ty),
                _ => Some(self.lent(mode, ty)),
            };
            out.extend(says.map(|says| Promise { of: Some(at), says }));
        }
        let whole = |says: String| Promise { of: None, says };
        // a value that owns or borrows covers memory; the others cannot overlap
        let owns = |ty| self.owner(self.held(ty, "option").unwrap_or(ty)).is_some();
        let covering = params.iter().filter(|(m, ty)| *m != Mode::Val || owns(*ty));
        let alone = params
            .iter()
            .any(|(m, ty)| *m == Mode::Mut || *m == Mode::Val && owns(*ty));
        if alone && covering.count() > 1 {
            out.push(whole(
                "No argument overlaps one that may be written to or is given away.".into(),
            ));
        }
        match f.ret_mode {
            Mode::Val => {}
            Mode::Shr => out.push(whole(
                "What is said above of the call holds for as long as the result is used.".into(),
            )),
            Mode::Mut => out.push(whole(
                "What is said above of the call holds for as long as the result is used, which then points to valid values.".into(),
            )),
        }
        let needs = f.needs.iter().filter_map(|slot| slot.permission).count();
        let file = self.resolved.world.file(f.file);
        for entry in &f.contract_tys[..needs] {
            let written = file.parsed.tree.node(entry.node).text(&file.text);
            out.push(whole(self.right(entry.mode, entry.ty, written)));
        }
        out
    }
}

/// Every `extern fn` of the program that has a body.
pub(super) fn entries(resolved: &Resolved, sigs: &Sigs) -> Vec<super::ForeignEntry> {
    use proverb_syntax::Kind as K;
    let names = ViewNames::new(resolved, sigs);
    let promises = Promises {
        resolved,
        sigs,
        names: &names,
    };
    let mut out = vec![];
    for (id, f) in sigs.fns.beside_image() {
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        if decl.child(K::Extern).is_none() || decl.child(K::Block).is_none() {
            continue;
        }
        let receiver = f.receiver.map(|_| "self".to_string());
        out.push(super::ForeignEntry {
            path: proverb_types::typed_out::fn_path(resolved, sigs, id),
            symbol: (f.vis == proverb_resolve::Vis::Public).then(|| f.name.clone()),
            file: f.file.0,
            node: f.node,
            params: receiver
                .into_iter()
                .chain(f.params.iter().map(|p| p.name.clone()))
                .collect(),
            promises: promises.of(f),
        });
    }
    out
}
