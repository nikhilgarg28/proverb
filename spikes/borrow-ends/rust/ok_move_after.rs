#![allow(unused)]
fn eat(v:Vec<u32>){} fn main(){ let v=vec![42u32]; let r=v.as_slice(); let n=r.len(); eat(v); }
