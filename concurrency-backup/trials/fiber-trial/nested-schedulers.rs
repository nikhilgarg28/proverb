// A scheduler that is itself something another scheduler can run.
use std::{cell::{Cell,RefCell},collections::VecDeque,future::Future,pin::Pin,rc::Rc,sync::Arc,task::{Context,Poll,Wake,Waker},time::Instant,sync::Mutex,sync::atomic::{AtomicBool,Ordering::*}};
struct Q{ready:Mutex<VecDeque<usize>>,host:Mutex<Option<Waker>>}
struct W{id:usize,q:Arc<Q>,queued:AtomicBool}
impl Wake for W{fn wake(self:Arc<Self>){self.wake_by_ref()} fn wake_by_ref(self:&Arc<Self>){ if !self.queued.swap(true,AcqRel){ self.q.ready.lock().unwrap().push_back(self.id); if let Some(h)=self.q.host.lock().unwrap().take(){h.wake()} } }}
type F=Pin<Box<dyn Future<Output=()>>>;
struct Sched{tasks:Vec<Option<(F,Arc<W>)>>,left:usize,q:Arc<Q>}
impl Sched{fn new()->Self{Sched{tasks:vec![],left:0,q:Arc::new(Q{ready:Mutex::new(VecDeque::new()),host:Mutex::new(None)})}}
 fn spawn(&mut self,f:impl Future<Output=()>+'static){let id=self.tasks.len();self.left+=1;self.q.ready.lock().unwrap().push_back(id);
  self.tasks.push(Some((Box::pin(f),Arc::new(W{id,q:self.q.clone(),queued:AtomicBool::new(true)}))));}}
// waiting for its fibers is an ordinary wait: when none is ready, it waits as a fiber would
impl Future for Sched{type Output=();fn poll(mut self:Pin<&mut Self>,cx:&mut Context)->Poll<()>{
 for _ in 0..64 {let id=self.q.ready.lock().unwrap().pop_front(); let Some(id)=id else{
    *self.q.host.lock().unwrap()=Some(cx.waker().clone()); if self.q.ready.lock().unwrap().is_empty(){return if self.left==0{Poll::Ready(())}else{Poll::Pending}} continue};
  if let Some((f,w))=self.tasks[id].as_mut(){w.queued.store(false,Release);let wk=Waker::from(w.clone());
   if f.as_mut().poll(&mut Context::from_waker(&wk)).is_ready(){self.tasks[id]=None;self.left-=1;}}
  if self.left==0{return Poll::Ready(())}}
 cx.waker().wake_by_ref();Poll::Pending}}
struct Nop;impl Wake for Nop{fn wake(self:Arc<Self>){}}
fn thread_run(mut s:Sched){let w=Waker::from(Arc::new(Nop));let mut c=Context::from_waker(&w);while Pin::new(&mut s).poll(&mut c).is_pending(){}}
#[derive(Default)]struct Chan{v:Cell<Option<u32>>,w:RefCell<Option<Waker>>}
struct Recv(Rc<Chan>);impl Future for Recv{type Output=u32;fn poll(self:Pin<&mut Self>,c:&mut Context)->Poll<u32>{match self.0.v.take(){Some(v)=>Poll::Ready(v),None=>{*self.0.w.borrow_mut()=Some(c.waker().clone());Poll::Pending}}}}
fn send(c:&Chan,v:u32){c.v.set(Some(v));if let Some(w)=c.w.borrow_mut().take(){w.wake()}}
async fn ping(a:Rc<Chan>,b:Rc<Chan>,n:u32){for i in 0..n{send(&a,i);Recv(b.clone()).await;}}
async fn pong(a:Rc<Chan>,b:Rc<Chan>,n:u32,log:Rc<Cell<u32>>){for _ in 0..n{let v=Recv(a.clone()).await;log.set(log.get()+1);send(&b,v);}}
fn main(){const N:u32=2_000_000;
 for r in 0..3{ 
  let l=Rc::new(Cell::new(0));let(a,b)=(Rc::new(Chan::default()),Rc::new(Chan::default()));
  let mut s=Sched::new();s.spawn(ping(a.clone(),b.clone(),N));s.spawn(pong(a,b,N,l.clone()));let t=Instant::now();thread_run(s);let one=t.elapsed();assert_eq!(l.get(),N);
  // ping and pong under one inner scheduler
  let l=Rc::new(Cell::new(0));let(a,b)=(Rc::new(Chan::default()),Rc::new(Chan::default()));
  let mut i=Sched::new();i.spawn(ping(a.clone(),b.clone(),N));i.spawn(pong(a,b,N,l.clone()));let mut s=Sched::new();s.spawn(i);let t=Instant::now();thread_run(s);let same=t.elapsed();assert_eq!(l.get(),N);
  // ping and pong under two different inner schedulers of one thread
  let l=Rc::new(Cell::new(0));let(a,b)=(Rc::new(Chan::default()),Rc::new(Chan::default()));
  let mut i=Sched::new();i.spawn(ping(a.clone(),b.clone(),N));let mut j=Sched::new();j.spawn(pong(a,b,N,l.clone()));let mut s=Sched::new();s.spawn(i);s.spawn(j);let t=Instant::now();thread_run(s);let two=t.elapsed();assert_eq!(l.get(),N);
  let f=|d:std::time::Duration|d.as_nanos() as f64/(2*N) as f64;
  println!("run {r}: one scheduler {:.0} ns per switch, both in one inner {:.0}, in two inner ones {:.0}",f(one),f(same),f(two));}}
