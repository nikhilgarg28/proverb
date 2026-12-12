//! Body authority after a call has resolved and checked normally: a body
//! opens from its declaring module and that module's descendants (RFC 0063).
//! The policy compares source identities, independently of the proof kernel.
use proverb_resolve::{ModuleId, World};
use std::collections::HashSet;

pub fn descendant(world: &World, ancestor: ModuleId, child: ModuleId) -> bool {
    if world.module(ancestor).package != world.module(child).package {
        return false;
    }
    let mut pending = vec![ancestor];
    let mut seen = HashSet::new();
    while let Some(module) = pending.pop() {
        if module == child {
            return true;
        }
        if seen.insert(module) {
            pending.extend(world.module(module).children.values().copied());
        }
    }
    false
}
