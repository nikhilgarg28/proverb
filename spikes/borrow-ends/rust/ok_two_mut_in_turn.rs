#![allow(unused)]
fn main(){ let mut x=1u32; let a=&mut x; *a=2; let b=&mut x; *b=42; }
