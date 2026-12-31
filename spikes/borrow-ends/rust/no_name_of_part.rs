#![allow(unused)]
struct P{a:u32,b:u32} fn main(){ let mut p=P{a:40,b:2}; let r=&p; let a=&r.a; p.a=1; println!("{}",a); }
