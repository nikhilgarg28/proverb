#![allow(unused)]
fn main(){ let mut x=1u32; let y=&x; let f=||*y; x=5; f(); }
