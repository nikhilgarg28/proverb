use std::{cell::Cell,future::Future,pin::Pin,task::{Context,Poll,Waker},collections::VecDeque,time::Instant,hint::black_box};
thread_local!{static READY:Cell<bool>=Cell::new(false);}
struct W(bool,u64,*mut u64); impl Future for W{type Output=();#[inline(never)] fn poll(mut self:Pin<&mut Self>,_:&mut Context)->Poll<()>{if self.0||READY.get(){Poll::Ready(())}else{self.0=true;unsafe{*self.2=(*self.2).wrapping_add(self.1)};Poll::Pending}}}
async fn f3(v:u64,s:*mut u64)->u64{let(a,b,c)=(v,v^5,v.wrapping_add(7));W(false,v,s).await;a.wrapping_add(b).wrapping_add(c)}
async fn f2(v:u64,s:*mut u64)->u64{let(a,b,c)=(v,v^3,v.wrapping_add(1));let r=f3(v.wrapping_mul(3),s).await;a.wrapping_add(b.wrapping_mul(r)).wrapping_add(c)}
async fn f1(v:u64,s:*mut u64)->u64{let(a,b)=(v,v^9);let mut buf=[v as i8;64];black_box(&mut buf);let r=f2(v.wrapping_add(2),s).await;a.wrapping_add(b.wrapping_mul(r)).wrapping_add(buf[(r&63)as usize]as i64 as u64)}
async fn f0(n:u64,s:*mut u64){let mut r=1;for _ in 0..n{r=f1(r,s).await}unsafe{*s=(*s).wrapping_add(r)}}
fn rss()->usize{std::fs::read_to_string("/proc/self/statm").unwrap().split(' ').nth(1).unwrap().parse::<usize>().unwrap()*4096}
fn run(n:usize,r:u64)->(f64,f64,u64,usize){let mut sums=vec![0u64;n];let m0=rss();let mut q:VecDeque<Pin<Box<dyn Future<Output=()>>>>=VecDeque::with_capacity(n);let mut sz=0;for s in sums.iter_mut(){let f=f0(r,s);sz=std::mem::size_of_val(&f);q.push_back(Box::pin(f))}
let t=Instant::now();let mut c=Context::from_waker(Waker::noop());while let Some(mut f)=q.pop_front(){if f.as_mut().poll(&mut c).is_pending(){q.push_back(f)}}
(t.elapsed().as_nanos()as f64/(n as f64*r as f64),(rss()-m0)as f64/n as f64,sums.iter().fold(0u64,|a,b|a.wrapping_add(*b)),sz)}
fn main(){for n in[1usize,1000,100000]{let r=20000000/n as u64/if n==100000{2}else{1};let(t,_,s,z)=run(n,r);println!("rust async {n:6} wait+wake {t:.1} ns, {z} B a future, sum {s:x}")}
READY.set(true);for _ in 0..2{let(t,_,s,_)=run(1,50000000);println!("rust async no wait {t:.2} ns sum {s:x}")}}
