#![allow(unused)]
struct E{key:u32,val:u32} fn get(m:&[E],k:u32)->Option<&E>{ m.iter().find(|e|e.key==k) } fn main(){ let mut m=[E{key:1,val:5},E{key:2,val:40}]; let old=match get(&m,2){Some(e)=>e.val,None=>0}; m[1].val=old+1; }
