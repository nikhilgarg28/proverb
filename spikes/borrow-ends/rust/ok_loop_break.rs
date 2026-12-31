#![allow(unused)]
fn main(){ let mut x=40u32; let mut i=0; loop { let r=&x; if i==2 {break;} let s=*r; x=s+1; i+=1; } }
