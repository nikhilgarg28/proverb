#![allow(unused)]
fn main(){ let mut x=20u32; let r=&x; let mut i=0; let mut s=2; while i<2 { s+=*r; i+=1; } x=s; }
