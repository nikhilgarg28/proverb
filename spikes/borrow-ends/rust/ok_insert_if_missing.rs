#![allow(unused)]
struct E{key:u32,val:u32} fn get(m:&[E],k:u32)->Option<&E>{ m.iter().find(|e|e.key==k) } fn main(){ let mut m=[E{key:1,val:5},E{key:2,val:7}]; let v=match get(&m,3){Some(e)=>e.val,None=>{m[0].val=42;42}}; }
