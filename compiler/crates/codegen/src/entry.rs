//! A host launcher must never infer eligibility from an erased signature.
use crate::{Result, VerifiedProgram};
use proverb_core::chapter13 as c;
use proverb_erase::Program;
use proverb_erase::chapter13::Checked13;

/// The function that the host starts, in one erased program. A cloned or
/// independently modified program cannot reuse it.
#[derive(Clone, Copy)]
pub struct Entry<'a> {
    program: &'a Program,
    id: usize,
}

/// The `main` of a checked chapter 13 program, selected from its checked
/// signature, never from the erased one.
pub struct CheckedMain(String);

impl CheckedMain {
    /// The function named `main` as the entry of `checked`.
    pub fn new(checked: &Checked13<'_>, main: &str) -> Result<Self> {
        let p = checked.program();
        let mut found = p.fns.names().enumerate().filter(|(_, n)| *n == main);
        let (at, _) = found
            .next()
            .ok_or("an executable needs a defined main function at the package root")?;
        if found.next().is_some() {
            return Err("an executable needs exactly one main function".into());
        }
        let sig = &p.fns[at].1;
        if sig.erased
            || sig.intrinsic.is_some()
            || sig.c_abi
            || !p.bodies.names().any(|n| n == main)
        {
            return Err("executable main must be an ordinary function with a checked body".into());
        }
        validate_entry_roots(sig, "an entry")?;
        let unit_or_u32 = match &sig.ret {
            c::FnResult::Owned {
                ty: c::Ty::Tuple { elems, .. },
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
        Ok(Self(main.to_owned()))
    }

    /// Its place in what the checked program was erased to. Erasure keeps
    /// the name, and compiles every runtime function without type
    /// parameters. A linker that knows the place says so in `at`.
    pub fn of<'a>(&self, verified: &'a VerifiedProgram, at: Option<usize>) -> Result<Entry<'a>> {
        let program = verified.interface().program();
        let named = |id: &usize| {
            let f = program.functions.get(*id);
            f.is_some_and(|f| f.name == self.0 && f.body.is_some())
        };
        let id = at.or_else(|| (0..program.functions.len()).find(named));
        let id = id.filter(named);
        let id = id.ok_or("compiler bug: the executable entry was not compiled")?;
        Ok(Entry { program, id })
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
    // The roots are std's (RFC 0080 D7): std's entry builds them and
    // passes them to main as ordinary arguments, so the host passes none.
    if !sig.type_params.is_empty()
        || !sig.generic.is_empty()
        || !sig.params.is_empty()
        || !sig.needs.is_empty()
        // A checked proof postcondition costs the host nothing. It may
        // ignore it, but cannot receive a linear value.
        || sig.results != 0
        || sig.gives.iter().any(|(_, ty)| !matches!(ty, c::LogicalTy::Ty { .. }))
    {
        return Err(format!(
            "{entry} must have no arguments, logical requirements, or logical results"
        ));
    }
    Ok(())
}
