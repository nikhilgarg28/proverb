#![allow(unused)]
fn main(){ let mut x=1u32; let c=x==1; let r=&x; if c { x=5; } println!("{}",r); }
