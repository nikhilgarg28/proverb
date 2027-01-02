w(){ printf '%s\n%s\n\nfn main() -> u32 { 42 }\n' 'use std::lifetime::{Lifetime, Ref};
use std::cell::PrimitiveCell;
use std::sync::Atomic;
use foundation::mem::Ptr;' "$2" > /tmp/w10/lk/$1.prvb; }
