// A model of a simulator that consists only of a `Policy` and a `Driver`. Rust futures stand in for fibers.
use std::{cell::RefCell,collections::*,future::Future,pin::Pin,rc::Rc,task::*,time::Instant as Real};
type Fib=usize; type Ns=u64;
trait Policy{fn ready(&mut self,f:Fib);fn next(&mut self)->Option<Fib>;}
enum Op{Send{to:usize,msg:u64},Recv{me:usize,fib:Fib,slot:Rc<RefCell<Option<u64>>>}}
trait Driver{fn now(&self)->Ns;fn start(&mut self,op:Op);fn wait(&mut self,until:Option<Ns>)->Vec<Fib>;}
struct Rng(u64);impl Rng{fn n(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0}fn below(&mut self,k:u64)->u64{self.n()%k}}
// ---- the simulator: who runs next is random, time and network are made up
struct RandomNext{q:Vec<Fib>,r:Rng}
impl Policy for RandomNext{fn ready(&mut self,f:Fib){self.q.push(f)}fn next(&mut self)->Option<Fib>{if self.q.is_empty(){None}else{let i=self.r.below(self.q.len() as u64) as usize;Some(self.q.swap_remove(i))}}}
struct FakeWorld{t:Ns,r:Rng,flying:BinaryHeap<std::cmp::Reverse<(Ns,u64,usize,u64)>>,seq:u64,boxes:HashMap<usize,VecDeque<u64>>,waiting:HashMap<usize,(Fib,Rc<RefCell<Option<u64>>>)>,loss:u64}
impl FakeWorld{fn hand(&mut self,to:usize)->Option<Fib>{if let Some(q)=self.boxes.get_mut(&to){if !q.is_empty(){if let Some((f,s))=self.waiting.remove(&to){*s.borrow_mut()=q.pop_front();return Some(f)}}}None}}
impl Driver for FakeWorld{fn now(&self)->Ns{self.t}
 fn start(&mut self,op:Op){match op{Op::Send{to,msg}=>{if self.r.below(100)>=self.loss{let d=1_000_000+self.r.below(200_000_000)*if self.r.below(50)==0{20}else{1};self.seq+=1;self.flying.push(std::cmp::Reverse((self.t+d,self.seq,to,msg)))}}
  Op::Recv{me,fib,slot}=>{self.waiting.insert(me,(fib,slot));}}}
 fn wait(&mut self,until:Option<Ns>)->Vec<Fib>{ // jumps to the next event instead of sleeping
  let mut w=vec![];for me in self.waiting.keys().copied().collect::<BTreeSet<_>>(){if let Some(f)=self.hand(me){w.push(f)}}if !w.is_empty(){return w}
  let n=self.flying.peek().map(|x|x.0.0);let t=match(n,until){(Some(a),Some(b))=>a.min(b),(Some(a),None)=>a,(None,Some(b))=>b,_=>return w};self.t=self.t.max(t);
  while let Some(x)=self.flying.peek(){if x.0.0>self.t{break}let std::cmp::Reverse((_,_,to,m))=self.flying.pop().unwrap();self.boxes.entry(to).or_default().push_back(m);if let Some(f)=self.hand(to){w.push(f)}}w}}
// ---- std's part, the same for every runtime: loop, timers, waiting
struct Rt{p:Box<dyn Policy>,d:Box<dyn Driver>,timers:BTreeSet<(Ns,Fib)>,cur:Fib,trace:u64,switches:u64}
thread_local!{static RT:RefCell<Option<Rt>> =RefCell::new(None);}
fn rt<R>(f:impl FnOnce(&mut Rt)->R)->R{RT.with(|r|f(r.borrow_mut().as_mut().unwrap()))}
struct Once(bool);impl Future for Once{type Output=();fn poll(mut self:Pin<&mut Self>,_:&mut Context)->Poll<()>{if self.0{Poll::Ready(())}else{self.0=true;Poll::Pending}}}
fn send(to:usize,msg:u64){rt(|r|r.d.start(Op::Send{to,msg}))}
async fn recv(me:usize,within:Option<Ns>)->Option<u64>{let s=Rc::new(RefCell::new(None));let at=rt(|r|{let f=r.cur;r.d.start(Op::Recv{me,fib:f,slot:s.clone()});within.map(|w|{let a=r.d.now()+w;r.timers.insert((a,f));a})});Once(false).await;rt(|r|if let Some(a)=at{r.timers.remove(&(a,r.cur));});let x=*s.borrow();x}
fn run(p:Box<dyn Policy>,d:Box<dyn Driver>,mut fibs:Vec<Pin<Box<dyn Future<Output=()>>>>)->(Ns,u64,u64){
 RT.with(|r|*r.borrow_mut()=Some(Rt{p,d,timers:BTreeSet::new(),cur:0,trace:14695981039346656037,switches:0}));for i in 0..fibs.len(){rt(|r|r.p.ready(i))}
 let mut done=vec![false;fibs.len()];let w=Waker::noop();let mut cx=Context::from_waker(&w);
 loop{while let Some(f)=rt(|r|r.p.next()){if done[f]{continue}rt(|r|{r.cur=f;r.switches+=1;r.trace=(r.trace^(f as u64)^r.d.now()).wrapping_mul(1099511628211)});if fibs[f].as_mut().poll(&mut cx).is_ready(){done[f]=true}}
  if done[1]{break} // the client has finished
  let ws=rt(|r|{let u=r.timers.first().map(|x|x.0);let mut w=r.d.wait(u);let n=r.d.now();while let Some(&(t,f))=r.timers.first(){if t>n{break}r.timers.pop_first();if !w.contains(&f){w.push(f)}}w});
  if ws.is_empty(){break}rt(|r|for f in ws{r.p.ready(f)})}
 rt(|r|(r.d.now(),r.trace,r.switches))}
// ---- the program under test. It knows nothing about the simulator
async fn server(total:Rc<RefCell<u64>>,fixed:bool){let mut seen=HashSet::new();loop{let Some(m)=recv(0,None).await else{continue};if !fixed||seen.insert(m){*total.borrow_mut()+=1;}send(1,m)}}
async fn client(n:u64){for i in 0..n{loop{send(0,i);let mut ok=false;loop{match recv(1,Some(1_000_000_000)).await{Some(a) if a==i=>{ok=true;break}Some(_)=>continue,None=>break}}if ok{break}}}} // asks again after 1 s
fn one(seed:u64,fixed:bool,n:u64)->(u64,Ns,u64,u64){let t=Rc::new(RefCell::new(0));let r=run(Box::new(RandomNext{q:vec![],r:Rng(seed*2+1)}),Box::new(FakeWorld{t:0,r:Rng(seed*7919+3),flying:Default::default(),seq:0,boxes:Default::default(),waiting:Default::default(),loss:2}),vec![Box::pin(server(t.clone(),fixed)),Box::pin(client(n))]);let v=*t.borrow();(v,r.0,r.1,r.2)}
fn main(){let n=10;let bad:Vec<u64>=(1..=1000).filter(|&s|one(s,false,n).0!=n).collect();println!("bug: {} of 1000 seeds count an order twice, first seed {:?}",bad.len(),bad.first());
 let s=bad[0];let a=one(s,false,n);let b=one(s,false,n);println!("seed {s} twice: totals {} {}, traces {:x} {:x}, same {}",a.0,b.0,a.2,b.2,a==b);
 println!("fixed: {} of 1000 seeds wrong",(1..=1000).filter(|&s|one(s,true,n).0!=n).count());
 let t=Real::now();let mut sim=0u128;let mut sw=0;for s in 1..=20000{let r=one(s,true,n);sim+=r.1 as u128;sw+=r.3;}let e=t.elapsed();println!("{:.0} simulated seconds, {} switches in {:.2} s: {:.0}x real time",sim as f64/1e9,sw,e.as_secs_f64(),sim as f64/1e9/e.as_secs_f64());}
