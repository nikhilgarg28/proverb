//! A host launcher must never infer eligibility from an erased signature.
use crate::Result;
use proverb_core::Ty;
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
        if f.body.is_none() || !f.linkage.is_internal() {
            return Err("executable main must be an ordinary function with a checked body".into());
        }
        if !f.params.is_empty()
            || !f.lparams.is_empty()
            || !f.needs.is_empty()
            || !f.needs_p.is_empty()
            || f.typed_postcondition
                .as_ref()
                .is_some_and(|p| p.requirement.is_some())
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
