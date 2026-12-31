#![allow(unused)]
fn main(){ let x=42u32; let mut best=None; if x==42 { best=Some(&x); } if let Some(r)=best { println!("{}",r); } }
