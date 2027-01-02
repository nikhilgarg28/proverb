use std::mem::{size_of as s, transmute};
fn by<T>(name:&str, x:T){ let p=&x as *const T as *const u8; let v:Vec<String>=(0..s::<T>()).map(|i|unsafe{format!("{:02x}",std::ptr::read_volatile(p.add(i)))}).collect(); println!("{name}: {} bytes  {}",s::<T>(),v.join(" ")); std::mem::forget(x);}
#[allow(dead_code)] struct A{a:u8,b:u32,c:u8}
fn main(){ let mut v:Vec<u32>=Vec::with_capacity(7); v.push(1);v.push(2);
 let w:[usize;3]=unsafe{transmute(std::ptr::read(&v))}; println!("vec words: cap at {:?}, ptr at {:?}, len at {:?}",w.iter().position(|x|*x==7),w.iter().position(|x|*x==v.as_ptr() as usize),w.iter().position(|x|*x==2));
 by("Some(5u32)",Some(5u32)); by("None<bool>",None::<bool>); by("Some(true)",Some(true)); by("Ok(5u32)",Ok::<u32,u8>(5)); by("Err(7u8)",Err::<u32,u8>(7)); by("None<&u8>",None::<&u8>); by("A",A{a:1,b:2,c:3});
 println!("Option<Vec> {} Option<Box> {} Option<char> {} Option<NonZeroU32> {} Result<(),bool> {}",s::<Option<Vec<u32>>>(),s::<Option<Box<u32>>>(),s::<Option<char>>(),s::<Option<std::num::NonZeroU32>>(),s::<Result<(),bool>>());}
