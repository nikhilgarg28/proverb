#![allow(unused)]
fn main(){ let mut x=1u32; let c=x==1; let a=&mut x; if c { *a=40; x+=1; } else { *a=7; } println!("{}",x); }
