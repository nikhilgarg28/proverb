//! A host launcher must never infer eligibility from an erased signature.
use crate::Result;
use proverb_core::Ty;
use proverb_core::chapter13 as c;
use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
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
impl Executable {
    /// The executable of a checked chapter 13 program whose entry is the
    /// function named `main`, erased under `policy`. The entry is selected
    /// from the checked signature, never from the erased one.
    pub fn chapter13(
        checked: &Checked13<'_>,
        main: &str,
        policy: Specialization,
        threads: usize,
    ) -> Result<Self> {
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
        if !sig.type_params.is_empty()
            || !sig.generic.is_empty()
            || !sig.params.is_empty()
            || !sig.needs.is_empty()
            || !sig.gives.is_empty()
        {
            return Err("executable main must have no arguments, logical requirements, or permission results".into());
        }
        let unit_or_u32 = match &sig.ret {
            c::FnResult::Owned {
                ty: c::Ty::Tuple { elems },
            } => elems.is_empty(),
            c::FnResult::Owned {
                ty:
                    c::Ty::Int {
                        width: 32,
                        signed: false,
                    },
            } => true,
            _ => false,
        };
        if !unit_or_u32 {
            return Err("executable main must return unit or u32".into());
        }
        let program = erase_with(checked, policy, threads).map_err(|e| e.to_string())?;
        let id = program
            .functions
            .iter()
            .position(|f| f.name == main)
            .ok_or("compiler bug: the entry function was not compiled")?;
        Ok(Self { program, id })
    }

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
