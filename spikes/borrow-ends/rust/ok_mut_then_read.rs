#![allow(unused)]
fn main(){ let mut x=1u32; let a=&mut x; *a=42; println!("{}",x); }
