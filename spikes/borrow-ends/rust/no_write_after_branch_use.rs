#![allow(unused)]
fn main(){ let mut x=40u32; let c=x==40; let r=&x; let mut s=0; if c { x=1; s=*r; } }
