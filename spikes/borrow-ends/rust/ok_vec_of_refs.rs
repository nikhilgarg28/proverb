#![allow(unused)]
fn main(){ let mut x=41u32; let r=&x; let mut v=Vec::new(); v.push(r); let s=v.len() as u32; x=s+41; }
