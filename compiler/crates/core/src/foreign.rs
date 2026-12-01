//! Foreign-entry admission uses original types and contracts, before erasure.
use crate::intern::FxMap;
use crate::syntax::*;

pub struct Interface<'a> {
    admitted: FxMap<&'a str, Option<bool>>,
}

pub fn check_export_names(p: &Program) -> Result<Interface<'_>, String> {
    let mut names = FxMap::default();
    let mut values = Values::new(p);
    for d in &p.structs {
        if !d.linkage.is_internal() && !values.admits(&Ty::Named(d.name.clone())) {
            return Err(format!(
                "{}: extern type is not a conservative C value type",
                d.name
            ));
        }
        if let Linkage::Export(name) = &d.linkage
            && (name.is_empty() || names.insert(name, ()).is_some())
        {
            return Err(format!(
                "{}: foreign export name is empty or duplicated",
                d.name
            ));
        }
    }
    for d in &p.enums {
        if !d.linkage.is_internal() {
            return Err(format!(
                "{}: extern enum representation is not supported",
                d.name
            ));
        }
    }
    for (name, ty) in &p.type_exports {
        if !values.admits(ty) {
            return Err(format!(
                "{name}: published alias target is not a conservative C value type"
            ));
        }
        if name.is_empty() || names.insert(name, ()).is_some() {
            return Err(format!(
                "{name}: foreign export name is empty or duplicated"
            ));
        }
    }
    for f in &p.fns {
        if let Linkage::Export(name) = &f.linkage
            && (name.is_empty() || names.insert(name, ()).is_some())
        {
            return Err(format!(
                "{}: foreign export name is empty or duplicated",
                f.name
            ));
        }
    }
    Ok(Interface {
        admitted: values.checked,
    })
}

struct Values<'a> {
    structs: FxMap<&'a str, &'a StructDecl>,
    // None while visiting, Some(result) when complete; cycles have no layout.
    checked: FxMap<&'a str, Option<bool>>,
}
impl<'a> Values<'a> {
    fn new(p: &'a Program) -> Self {
        Self {
            structs: p.structs.iter().map(|s| (s.name.as_str(), s)).collect(),
            checked: FxMap::default(),
        }
    }
    fn admits(&mut self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(32) | Ty::Bool => true,
            Ty::Named(n) => {
                if let Some(v) = self.checked.get(n.as_str()) {
                    return v.unwrap_or(false);
                }
                let Some(d) = self.structs.get(n.as_str()).copied() else {
                    return false;
                };
                self.checked.insert(&d.name, None);
                let valid = !d.linkage.is_internal()
                    && d.copy
                    && d.plain
                    && !d.fields.is_empty()
                    && d.fields.iter().all(|(_, t)| self.admits(t));
                self.checked.insert(&d.name, Some(valid));
                valid
            }
            _ => false,
        }
    }
}

pub fn check_definition(p: &Program, f: &FnDecl) -> Result<(), String> {
    check_export_names(p)?.check_definition(f)
}
impl Interface<'_> {
    fn admits(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(32) | Ty::Bool => true,
            Ty::Named(n) => self.admitted.get(n.as_str()) == Some(&Some(true)),
            _ => false,
        }
    }
    pub fn check_definition(&self, f: &FnDecl) -> Result<(), String> {
        if f.linkage.is_internal() {
            return Ok(());
        }
        if f.body.is_none() {
            return if matches!(f.linkage, Linkage::Export(_)) {
                Err("a named export must have a checked body".into())
            } else {
                Ok(())
            };
        }
        if !f.lparams.is_empty() {
            return Err("defined extern functions cannot have logical parameters".into());
        }
        if !f.needs.is_empty() || !f.needs_p.is_empty() {
            return Err("defined extern functions cannot have a nonempty needs block".into());
        }
        if !f.gives.is_empty() {
            return Err("defined extern functions cannot return permissions".into());
        }
        for a in &f.params {
            if a.mode != Mode::Val {
                return Err(format!(
                    "extern parameter {} must be passed by value",
                    a.name
                ));
            }
            if !self.admits(&a.ty) {
                return Err(format!(
                    "extern parameter {} is not a conservative C value type",
                    a.name
                ));
            }
        }
        if f.ret != Ty::Unit && !self.admits(&f.ret) {
            return Err("extern result is not a conservative C value type".into());
        }
        Ok(())
    }
}

/// The test runner is an unchecked host entry too. Validate the original
/// signature before its logical preconditions can disappear.
pub fn check_test_entry(p: &Program) -> Result<(), String> {
    let f = p.fn_("main").ok_or("no core main")?;
    if f.body.is_none()
        || !f.params.is_empty()
        || !f.lparams.is_empty()
        || !f.needs.is_empty()
        || !f.needs_p.is_empty()
        || !f.gives.is_empty()
    {
        return Err("test entry main must have a body and no arguments, logical requirements, or permission results".into());
    }
    if !matches!(f.ret, Ty::Int(32) | Ty::Bool | Ty::Unit) {
        return Err("test entry main must return u32, bool, or unit".into());
    }
    Ok(())
}
