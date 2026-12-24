//! Core declarations relative to the kernel prelude. Keep their term
//! store alive across independent checker and backend runs.
use proverb_core::chapter13::{self as c, Program};
use proverb_store::terms::Store;

pub struct PreludeProgram {
    base: std::sync::Arc<Store>,
    pub program: Program,
}

impl PreludeProgram {
    pub fn new(store: Store, program: Program) -> Self {
        Self {
            base: store.into(),
            program,
        }
    }

    pub fn store(&self) -> Store {
        Store::over_sealed(self.base.clone())
    }

    pub fn parse(text: &str) -> Result<Self, String> {
        let mut st = c::new_store();
        let mut de = serde_json::Deserializer::from_str(text);
        de.disable_recursion_limit();
        let own = c::terms::with_store(&mut st, || {
            <Program as serde::Deserialize>::deserialize(&mut de)
        })
        .map_err(|e| e.to_string())?;
        de.end().map_err(|e| e.to_string())?;
        Ok(Self {
            base: st.into(),
            program: own.after(c::prelude()),
        })
    }

    pub fn json(self) -> String {
        let mut st = self.store();
        let own = self
            .program
            .declarations_after(c::prelude())
            .expect("program extends the prelude");
        c::terms::with_store(&mut st, || serde_json::to_string(&own)).expect("a program serializes")
    }
}
