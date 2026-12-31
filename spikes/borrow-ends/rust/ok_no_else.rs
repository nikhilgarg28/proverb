#![allow(unused)]
fn main(){ let mut x=41u32; let c=x==41; let r=&x; let mut s=0; if c { s=*r; } x=s+1; }
