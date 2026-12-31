#![allow(unused)]
fn main(){ let mut x=41u32; let y=&x; let f=||*y; let s=f(); x=s+1; }
