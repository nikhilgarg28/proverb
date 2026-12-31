#![allow(unused)]
struct H<'a>{r:&'a u32} fn main(){ let mut x=41u32; let h=H{r:&x}; let s=*h.r; x=s+1; }
