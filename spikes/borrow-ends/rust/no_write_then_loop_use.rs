#![allow(unused)]
fn main(){ let mut x=1u32; let r=&x; let mut i=0; let mut s=0; while i<2 { s+=*r; x=5; i+=1; } }
