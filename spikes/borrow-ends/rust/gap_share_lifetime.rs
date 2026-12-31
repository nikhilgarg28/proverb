#![allow(unused)]
fn pick<'a>(a:&'a u32,b:&'a u32)->&'a u32{ if a>b {a} else {b} } fn main(){ let x=42u32; let y=1u32; let a=&x; let b=&y; pick(a,b); }
