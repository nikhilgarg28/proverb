#![allow(unused)]
fn main(){ let mut x=40u32; let mut i=0; while i<2 { let r=&x; let s=*r; x=s+1; i+=1; } }
