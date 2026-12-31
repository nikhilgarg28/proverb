#![allow(unused)]
fn eat(v:Vec<u32>){} fn main(){ let v=vec![42u32]; let r=v.as_slice(); eat(v); println!("{}",r.len()); }
