#![allow(unused)]
fn main(){ let mut x=1u32; let y=41u32; let a=&x; let b=&y; let s=*a; x=s; println!("{}",*b+x); }
