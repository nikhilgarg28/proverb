use std::sync::{Arc,Mutex};
fn main(){ let n:u32=std::env::args().nth(1).unwrap().parse().unwrap(); let s=Arc::new(Mutex::new(0u64));
let h:Vec<_>=(0..n).map(|_|{let s=s.clone();std::thread::spawn(move||{for _ in 0..5_000_000u64{let mut g=s.lock().unwrap(); *g=g.wrapping_add(1);}})}).collect();
for x in h{x.join().unwrap();} assert_eq!(*s.lock().unwrap(), n as u64*5_000_000); }
