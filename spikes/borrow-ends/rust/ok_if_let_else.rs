#![allow(unused)]
struct E{key:u32,val:u32} fn get(m:&[E],k:u32)->Option<&E>{ m.iter().find(|e|e.key==k) } fn main(){ let mut m=[E{key:1,val:5},E{key:2,val:7}]; let mut v=0; if let Some(e)=get(&m,3) { v=e.val; } else { m[0].val=42; } }
