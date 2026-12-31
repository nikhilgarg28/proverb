#![allow(unused)]
struct P{a:u32,b:u32} fn main(){ let mut p=P{a:40,b:1}; let r=&p.a; p.b=2; println!("{}",*r+p.b); }
