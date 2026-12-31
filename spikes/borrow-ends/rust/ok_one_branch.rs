#![allow(unused)]
fn main(){ let mut x=41u32; let c=x==41; let r=&x; if c { let s=*r; x=s+1; } else { x=7; } }
