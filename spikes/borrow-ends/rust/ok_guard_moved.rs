#![allow(unused)]
struct G<'a>{r:&'a u32} impl Drop for G<'_>{fn drop(&mut self){}} fn done(g:G<'_>){} fn main(){ let mut x=1u32; let g=G{r:&x}; done(g); x=42; }
