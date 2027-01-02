use std::sync::*; use std::thread;
fn main(){ let one=std::env::args().nth(1).is_some();
 if one { let l=Mutex::new(0u64); for _ in 0..100_000_000u32 { *l.lock().unwrap()+=1; } assert!(l.into_inner().unwrap()==100_000_000); return; }
 let s=Arc::new(Mutex::new(0u64)); let h:Vec<_>=(0..2).map(|_|{let s=s.clone(); thread::spawn(move|| for _ in 0..20_000_000u32 {*s.lock().unwrap()+=1;})}).collect();
 for _ in 0..20_000_000u32 {*s.lock().unwrap()+=1;} for x in h {x.join().unwrap();} assert!(*s.lock().unwrap()==60_000_000); }
