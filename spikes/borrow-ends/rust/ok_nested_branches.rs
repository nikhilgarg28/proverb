#![allow(unused)]
fn main(){ let mut x=40u32; let c=x==40; let r=&x; if c { if *r==40 { x=41; } else { x=0; } x+=1; } }
