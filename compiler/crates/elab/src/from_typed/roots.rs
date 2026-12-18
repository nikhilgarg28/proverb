//! Owned root permissions are explicit arguments of Core joins. Borrowed
//! permissions survive automatically. Roots have a constant type and no
//! source-level rebinding, so liveness reduces to reachability of a use.
//! Leave indexed permissions to their own (potentially changing) contracts.
use super::c::{FnSig, LArg, LogicalTy, Mode, RVal, Stmt};
use std::collections::BTreeSet;

pub(super) fn thread(sig: &FnSig, body: &mut Stmt) {
    for need in &sig.needs {
        if need.mode != Mode::Val || !matches!(need.ty, LogicalTy::Root { .. }) {
            continue;
        }
        let mut root = Root {
            name: &need.name,
            ty: &need.ty,
            live: BTreeSet::new(),
            emit: false,
        };
        // Visit continuations first. A back edge can make additional
        // joins live, including joins nested inside another loop.
        loop {
            let before = root.live.len();
            root.walk(body, &need.name);
            if root.live.len() == before {
                break;
            }
        }
        if !root.live.is_empty() {
            root.emit = true;
            root.walk(body, &need.name);
        }
    }
}

struct Root<'a> {
    name: &'a str,
    ty: &'a LogicalTy,
    live: BTreeSet<String>,
    emit: bool,
}

impl Root<'_> {
    fn uses(&self, args: &mut [LArg], at: &str) -> bool {
        let mut used = false;
        for arg in args {
            if let LArg::Perm { k, .. } = arg
                && k == self.name
            {
                used = true;
                if self.emit {
                    *k = at.into();
                }
            }
        }
        used
    }

    fn edge(&self, target: &str, args: &mut Vec<LArg>, at: &str) -> bool {
        let live = self.live.contains(target);
        if live && self.emit {
            args.push(LArg::Perm {
                k: at.into(),
                mode: Mode::Val,
            });
        }
        live
    }

    fn continuation(
        &mut self,
        target: &str,
        params: &mut Vec<(String, LogicalTy)>,
        body: &mut Stmt,
    ) -> bool {
        let name = format!("{target}.root.{}", self.name);
        let used = self.walk(body, &name);
        if used {
            if self.emit {
                params.push((name, self.ty.clone()));
            } else {
                self.live.insert(target.to_owned());
            }
        }
        used
    }

    fn walk(&mut self, mut stmt: &mut Stmt, at: &str) -> bool {
        use Stmt::*;
        let mut used = false;
        loop {
            stmt = match stmt {
                Join {
                    j,
                    params,
                    body,
                    rest,
                    ..
                } => {
                    self.continuation(j, params, body);
                    rest
                }
                Loop {
                    l,
                    params,
                    inits,
                    exit_params,
                    body,
                    rest,
                    ..
                } => {
                    self.continuation(&format!("{l}.exit"), exit_params, rest);
                    self.continuation(l, params, body);
                    return used | self.edge(l, inits, at);
                }
                Jump { j, args } | Continue { l: j, args } => return used | self.edge(j, args, at),
                Break { l, args } => return used | self.edge(&format!("{l}.exit"), args, at),
                Ret { gives, .. } | RetPlaces { gives, .. } => return used | self.uses(gives, at),
                Abort { k } => {
                    if k == self.name {
                        if self.emit {
                            *k = at.into();
                        }
                        return true;
                    }
                    return used;
                }
                Absurd { .. } => return used,
                Case { arms, .. } => {
                    for (_, (_, arm)) in arms {
                        used |= self.walk(arm, at);
                    }
                    return used;
                }
                CasePlace { arms, .. } => {
                    for (_, arm) in arms {
                        used |= self.walk(arm, at);
                    }
                    return used;
                }
                Assign {
                    r: RVal::Call { largs, .. },
                    rest,
                    ..
                }
                | HoldCall { largs, rest, .. } => {
                    used |= self.uses(largs, at);
                    rest
                }
                Var { rest, .. }
                | Assign { rest, .. }
                | LetE { rest, .. }
                | Take { rest, .. }
                | Put { rest, .. }
                | Unpack { rest, .. }
                | Destruct { rest, .. }
                | Pack { rest, .. }
                | Select { rest, .. }
                | SelectVal { rest, .. }
                | EndE { rest, .. }
                | Clear { rest, .. }
                | Bind { rest, .. }
                | Hold { rest, .. }
                | Release { rest, .. }
                | Enter { rest, .. }
                | OpenAny { body: rest, .. }
                | AnyHold { rest, .. } => rest,
            }
        }
    }
}
