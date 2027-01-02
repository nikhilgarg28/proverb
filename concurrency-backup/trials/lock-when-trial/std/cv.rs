use std::sync::*; use std::thread;
struct Line{len:u32,out:u32}
fn main(){let a:Vec<u32>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();
let (lim,times)=(a[0],a[1]);
let s=Arc::new((Mutex::new(Line{len:0,out:0}),Condvar::new(),Condvar::new()));
let hs:Vec<_>=(0..4).map(|i|{let s=s.clone();thread::spawn(move||for _ in 0..times{
 if i%2==0{let mut q=s.1.wait_while(s.0.lock().unwrap(),|q|q.len>=lim).unwrap();q.len+=1;drop(q);s.2.notify_one();}
 else{let mut q=s.2.wait_while(s.0.lock().unwrap(),|q|q.len==0).unwrap();q.len-=1;q.out+=1;drop(q);s.1.notify_one();}
})}).collect();for h in hs{h.join().unwrap()}
std::process::exit(if s.0.lock().unwrap().out==2*times{42}else{1})}
