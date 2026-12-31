#![allow(unused)]
fn main(){ let mut x=1u32; let a=&mut x; let b=&mut x; *a=2; *b=3; }
