#![allow(unused)]
fn f(c:bool)->u32{ let mut x=40u32; let r=&x; if c {return *r;} x=2; x } fn main(){ f(true); }
