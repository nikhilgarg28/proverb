// a call handed to a helper thread and back, against calling it directly
use std::{sync::mpsc::sync_channel,thread,time::{Duration,Instant},hint::black_box};
#[inline(never)] fn work(x:u64)->u64{black_box(x)+1}
fn main(){let (a,b)=sync_channel::<u64>(1);let(c,d)=sync_channel::<u64>(1);
 let h=thread::spawn(move||{while let Ok(x)=b.recv(){if c.send(work(x)).is_err(){break}}});
 for _ in 0..3{const N:u64=50_000;let t=Instant::now();let mut s=0;for i in 0..N{s+=work(i)}let one=t.elapsed().as_nanos() as f64/N as f64;
  let mut v:Vec<u64>=Vec::with_capacity(N as usize);let t=Instant::now();for i in 0..N{let t=Instant::now();a.send(i).unwrap();s+=d.recv().unwrap();v.push(t.elapsed().as_nanos() as u64)}let hop=t.elapsed().as_nanos() as f64/N as f64;v.sort();
  let mut w:Vec<u64>=vec![];for i in 0..2000{thread::sleep(Duration::from_micros(50));let t=Instant::now();a.send(i).unwrap();s+=d.recv().unwrap();w.push(t.elapsed().as_nanos() as u64)}w.sort();
  println!("direct {one:.1} ns, helper busy mean {hop:.0} median {} ns, helper idle median {} ns ({s})",v[v.len()/2],w[w.len()/2]);}
 drop(a);h.join().unwrap();}
