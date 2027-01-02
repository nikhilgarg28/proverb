use std::sync::*;use std::thread;use std::time::*;
fn run(n:usize,times:u64)->f64{let m=Arc::new(Mutex::new(0u64));let s=Instant::now();let v:Vec<_>=(0..n).map(|_|{let m=m.clone();thread::spawn(move||for _ in 0..times{let mut g=m.lock().unwrap();*g=std::hint::black_box(g.wrapping_add(1));})}).collect();for t in v{t.join().unwrap()}assert_eq!(*m.lock().unwrap(),n as u64*times);s.elapsed().as_secs_f64()}
fn main(){for _ in 0..3{println!("rust solo {:.2} contended {:.2}",run(1,50_000_000),run(4,2_000_000));}}
