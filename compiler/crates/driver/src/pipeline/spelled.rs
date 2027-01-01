//! The C type of a pointer to a function, spelled from its own type
//! (`foreign.callback.type`).
use proverb_c_headers::c_integer;
use proverb_codegen::{c_beside, c_pointer};
use proverb_resolve::ItemId;
use proverb_types::{Kind, Sigs, Std, Ty, ViewNames};

pub(super) struct Spelled<'a> {
    pub sigs: &'a Sigs,
    pub names: &'a ViewNames<'a>,
    /// The enum `Option`.
    pub option: Option<ItemId>,
}

impl Spelled<'_> {
    /// `ty`, a pointer to a function.
    pub fn function(&self, ty: Ty) -> String {
        let interner = &self.sigs.interner;
        let Kind::FnPtr(params, ret, _) = interner.global_kind(ty) else {
            unreachable!("only a pointer to a function is spelled so");
        };
        let mut args = vec![];
        for &param in interner.global_list(params) {
            match interner.global_kind(param) {
                // C passes nothing for what the callback needs
                // (`foreign.callback.pointer`)
                Kind::Entry(..) => {}
                Kind::Lent(lent, exclusive) => self.lent(lent, exclusive, &mut args),
                _ => args.push(self.value(param)),
            }
        }
        if args.is_empty() {
            args.push("void".into());
        }
        let ret = match interner.global_kind(ret) {
            Kind::Tuple(_) => "void".into(),
            _ => self.value(ret),
        };
        c_beside(&ret, &format!("(*)({})", args.join(", ")))
    }

    /// A borrow, which is one pointer, or two parameters if it is of a slice.
    fn lent(&self, ty: Ty, exclusive: bool, args: &mut Vec<String>) {
        let to = match self.sigs.interner.global_kind(ty) {
            Kind::Str => "char".into(),
            Kind::Slice(element) => self.value(element),
            _ if self.names.c_text(ty) => "char".into(),
            // whatever it is, so that one type of pointer is one type in C
            _ => "void".into(),
        };
        args.push(c_pointer(&to, exclusive));
        if let Kind::Str | Kind::Slice(_) = self.sigs.interner.global_kind(ty) {
            args.push("size_t".into());
        }
    }

    fn value(&self, ty: Ty) -> String {
        self.plain(ty).unwrap_or_else(|| "void *".into())
    }

    /// The type of a plain value, or none for what C has only the address of.
    fn plain(&self, ty: Ty) -> Option<String> {
        let interner = &self.sigs.interner;
        Some(match interner.global_kind(ty) {
            Kind::Int(int) => c_integer(int)?.into(),
            Kind::Float(32) => "float".into(),
            Kind::Float(64) => "double".into(),
            Kind::Bool => "bool".into(),
            Kind::Char => "uint32_t".into(),
            Kind::FnPtr(..) => self.function(ty),
            Kind::Std(Std::Ptr, to) => {
                let to = self.plain(interner.global_list(to)[0]);
                c_pointer(&to.unwrap_or_else(|| "void".into()), true)
            }
            Kind::Adt(id, held) if Some(id) == self.option => {
                self.value(interner.global_list(held)[0])
            }
            Kind::Adt(id, _) => {
                let d = self.sigs.adts.get(&id).filter(|d| d.foreign)?;
                d.name.clone()
            }
            _ => return None,
        })
    }
}
