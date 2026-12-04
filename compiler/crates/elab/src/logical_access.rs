//! Body authority after a call has resolved and checked normally. The policy
//! compares source identities, independently of the mathematical proof kernel.
use proverb_resolve::{ModuleId, World};
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constructor {
    Declaration(u32),
    Primitive(u32),
    Tuple(usize),
}
#[derive(Clone, Copy)]
pub struct Context {
    pub module: ModuleId,
    pub receiver: Option<Constructor>,
}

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
pub fn permits(world: &World, caller: Context, owner: Context) -> bool {
    owner.receiver.is_none_or(|r| caller.receiver == Some(r))
        && descendant(world, owner.module, caller.module)
}

pub fn constructor(checked: &proverb_types::Checked, ty: proverb_types::Ty) -> Option<Constructor> {
    use proverb_types::Kind;
    let interner = &checked.sigs.interner;
    Some(match interner.global_kind(ty) {
        Kind::Adt(id, _) => Constructor::Declaration(id.0),
        Kind::Tuple(list) => Constructor::Tuple(interner.global_list(list).len()),
        Kind::Int(ty) => {
            Constructor::Primitive(proverb_types::IntTy::ALL.iter().position(|t| *t == ty)? as u32)
        }
        Kind::Float(32) => Constructor::Primitive(10),
        Kind::Float(64) => Constructor::Primitive(11),
        Kind::Bool => Constructor::Primitive(12),
        Kind::Char => Constructor::Primitive(13),
        Kind::Str => Constructor::Primitive(14),
        Kind::Never => Constructor::Primitive(15),
        Kind::Std(proverb_types::Std::Ptr, _) => Constructor::Primitive(16),
        Kind::Array(..) => Constructor::Primitive(17),
        Kind::Slice(_) => Constructor::Primitive(18),
        _ => return None,
    })
}
