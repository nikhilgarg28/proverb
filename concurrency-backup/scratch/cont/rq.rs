use std::sync::{Arc,Mutex};
fn mix(x:u64,n:u32)->u64{let mut y=x;for _ in 0..n{y=y.wrapping_mul(6364136223846793005).wrapping_add(1);}y}
fn main(){ let n:u32=std::env::args().nth(1).unwrap().parse().unwrap(); let s=Arc::new(Mutex::new(0u64));
let h:Vec<_>=(0..n).map(|_|{let s=s.clone();std::thread::spawn(move||{let mut o=1000000u64;for _ in 0..1_000_000u64{o=mix(o,60);let mut g=s.lock().unwrap(); *g=mix(*g,60);} if o==7{*s.lock().unwrap()=7;}})}).collect();
for x in h{x.join().unwrap();} assert!(*s.lock().unwrap()!=7); }
