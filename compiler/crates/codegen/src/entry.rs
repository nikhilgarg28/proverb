//! A host launcher must never infer eligibility from an erased signature.
use crate::Result;
use proverb_core::Ty;
use proverb_core::chapter13 as c;
use proverb_erase::chapter13::{Checked13, Erasure, Foreign, Specialization};
use proverb_erase::{Checked, Program};

/// Selected from checked original core, while caller obligations still exist.
pub struct EntrySource<'a, 'p> {
    checked: &'a Checked<'p>,
    id: usize,
}
/// The erased program and its entry remain owned together and immutable. A
/// cloned or independently modified IR cannot reuse this program's entry token.
pub struct Executable {
    program: Program,
    id: usize,
}
#[derive(Clone, Copy)]
pub struct Entry<'a> {
    program: &'a Program,
    id: usize,
}
impl<'a, 'p> EntrySource<'a, 'p> {
    pub fn new(checked: &'a Checked<'p>) -> Result<Self> {
        let (id, f) = checked
            .source()
            .fns
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == "main")
            .ok_or("an executable needs a defined main function at the package root")?;
        if f.body.is_none() || !f.linkage.is_internal() || f.permission_step {
            return Err("executable main must be an ordinary function with a checked body".into());
        }
        if !f.params.is_empty()
            || !f.lparams.is_empty()
            || !f.needs.is_empty()
            || f.requires_caller_proof()
            || !f.gives.is_empty()
        {
            return Err("executable main must have no arguments, logical requirements, or permission results".into());
        }
        if !matches!(f.ret, Ty::Unit | Ty::Int(32)) {
            return Err("executable main must return unit or u32".into());
        }
        Ok(Self { checked, id })
    }
    pub fn erase(self, threads: usize) -> Result<Executable> {
        Ok(Executable {
            program: proverb_erase::erase(self.checked, threads).map_err(|e| e.to_string())?,
            id: self.id,
        })
    }
}
/// The entry of a checked chapter 13 program, selected from its checked
/// signature, never from the erased one.
pub struct EntrySource13<'a, 'p> {
    checked: &'a Checked13<'p>,
    main: String,
}
impl<'a, 'p> EntrySource13<'a, 'p> {
    /// The function named `main` as the entry of `checked`.
    pub fn new(checked: &'a Checked13<'p>, main: &str) -> Result<Self> {
        let p = checked.program();
        let mut found = p.fns.iter().filter(|(n, _)| n == main).map(|(_, s)| s);
        let sig = found
            .next()
            .ok_or("an executable needs a defined main function at the package root")?;
        if found.next().is_some() {
            return Err("an executable needs exactly one main function".into());
        }
        if sig.erased
            || sig.intrinsic.is_some()
            || sig.c_abi
            || !p.bodies.iter().any(|(n, _)| n == main)
        {
            return Err("executable main must be an ordinary function with a checked body".into());
        }
        validate_entry_roots(sig, "an entry")?;
        let unit_or_u32 = match &sig.ret {
            c::FnResult::Owned {
                ty: c::Ty::Tuple { elems },
            } => elems.is_empty(),
            c::FnResult::Owned {
                ty:
                    c::Ty::Int {
                        width: 32,
                        signed: false,
                        size: false,
                    },
            } => true,
            _ => false,
        };
        if !unit_or_u32 {
            return Err("executable main must return unit or u32".into());
        }
        Ok(Self {
            checked,
            main: main.to_string(),
        })
    }
    /// The program erased under `policy`, with its entry.
    pub fn erase(
        self,
        target: proverb_target::Target,
        policy: Specialization,
        threads: usize,
    ) -> std::result::Result<Executable, proverb_erase::Error> {
        self.erase_foreign(target, policy, threads, &Foreign::default())
    }
    /// Publish before issuing the immutable program/entry pair.
    pub fn erase_foreign(
        self,
        target: proverb_target::Target,
        policy: Specialization,
        threads: usize,
        foreign: &Foreign,
    ) -> std::result::Result<Executable, proverb_erase::Error> {
        let program =
            Erasure::new(self.checked, target, policy)?.collect_foreign(threads, foreign)?;
        let id = program
            .functions
            .iter()
            .position(|f| f.name == self.main)
            .expect("erasure compiles every runtime function with no type parameters");
        Ok(Executable { program, id })
    }
}
impl Executable {
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn entry(&self) -> Entry<'_> {
        Entry {
            program: &self.program,
            id: self.id,
        }
    }
}
impl Entry<'_> {
    pub fn function(&self) -> usize {
        self.id
    }
    pub fn check_program(&self, program: &Program) -> Result<()> {
        if std::ptr::eq(self.program, program) {
            Ok(())
        } else {
            Err("compiler bug: executable entry belongs to a different erased program".into())
        }
    }
}

/// The same external root policy applies to main and checked test bridges.
/// Calling either from a function still requires the ordinary evidence.
pub fn validate_entry_roots(sig: &c::FnSig, entry: &str) -> Result<()> {
    if !sig.type_params.is_empty()
        || !sig.generic.is_empty()
        || !sig.params.is_empty()
        // A checked proof postcondition costs the host nothing. It may
        // ignore it, but cannot receive a permission or a linear capture.
        || sig.results != 0
        || sig.gives.iter().any(|(_, ty)| !matches!(ty, c::LogicalTy::Ty { .. }))
    {
        return Err(format!(
            "{entry} must have no arguments, logical requirements, or permission results"
        ));
    }
    // `fn.entry.roots`: the entry's `needs` holds root permissions by
    // value, each at most once, and nothing else; one of each exists
    // when the program starts. They are logical, so nothing is passed.
    let mut roots = vec![];
    for n in &sig.needs {
        match (&n.mode, &n.ty) {
            (c::Mode::Val, c::LogicalTy::Root { r }) if n.perm && n.after.is_none() => {
                if roots.contains(r) {
                    return Err(format!("{entry} may list each root once"));
                }
                roots.push(*r);
            }
            (_, c::LogicalTy::Root { .. }) => {
                return Err(format!("{entry} takes its roots by value"));
            }
            _ => {
                return Err(format!(
                    "{entry} may need only root permissions (Abort, Heap, Globals)"
                ));
            }
        }
    }
    Ok(())
}
