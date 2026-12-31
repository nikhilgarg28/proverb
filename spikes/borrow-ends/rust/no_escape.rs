#![allow(unused)]
fn main(){ let mut keep=None; { let x=42u32; let r=&x; keep=Some(r); } if let Some(r)=keep { println!("{}",r); } }
