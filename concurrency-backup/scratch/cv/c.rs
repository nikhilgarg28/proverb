// What one sleeper with a condition that stays false costs those who take the lock.
use std::sync::{Mutex,Condvar,Arc,atomic::*}; use std::time::Instant; use std::hint::black_box;
struct S{ n:u64, go:bool }
fn run(kind:u32, threads:usize, sleepers:usize, iters:u64)->f64{
  let m=Arc::new((Mutex::new(S{n:0,go:false}),Condvar::new())); let looks=Arc::new(AtomicU64::new(0));
  let ss:Vec<_>=(0..sleepers).map(|_|{let m=m.clone();let looks=looks.clone();std::thread::spawn(move||{let mut g=m.0.lock().unwrap(); while !g.go {looks.fetch_add(1,Ordering::Relaxed); g=m.1.wait(g).unwrap();}})}).collect();
  std::thread::sleep(std::time::Duration::from_millis(50));
  let cond: Vec<fn(&S)->bool> = (0..sleepers).map(|_| black_box((|s:&S| s.go) as fn(&S)->bool)).collect(); let cond=Arc::new(cond);
  let t=Instant::now();
  let ws:Vec<_>=(0..threads).map(|_|{let m=m.clone();let cond=cond.clone();std::thread::spawn(move||for _ in 0..iters{
     let mut g=m.0.lock().unwrap(); g.n+=1; 
     match kind {0=>drop(g), 1=>{drop(g); m.1.notify_all();}, _=>{ let any=cond.iter().any(|c|c(&g)); drop(g); if any {m.1.notify_all();}}}
  })}).collect(); for w in ws{w.join().unwrap();}
  let e=t.elapsed().as_nanos() as f64/(iters as f64*threads as f64);
  m.0.lock().unwrap().go=true; m.1.notify_all(); for s in ss{s.join().unwrap();} e }
fn main(){ for (th,sl) in [(1,1),(1,8),(2,1)] { println!("{th} takers, {sl} sleepers: no wake {:.0} ns, wake each time {:.0} ns, unlocker looks {:.0} ns", run(0,th,sl,2_000_000), run(1,th,sl,60_000), run(2,th,sl,2_000_000)); } }
