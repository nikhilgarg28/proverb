#![allow(unused)]
fn main(){ let mut x=41u32; let o=Some(1u32); let r=&x; match o { Some(n)=>{ let s=*r; x=s+n; } None=>{ x=0; } } }
