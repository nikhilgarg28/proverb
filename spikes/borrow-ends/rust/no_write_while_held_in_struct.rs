#![allow(unused)]
struct H<'a>{r:&'a u32} fn main(){ let mut x=1u32; let h=H{r:&x}; x=5; println!("{}",h.r); }
