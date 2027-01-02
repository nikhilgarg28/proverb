// Bounded queue, producers and consumers: std Mutex+Condvar against a lock whose
// unlocker checks the sleepers' conditions. HAND=true hands the lock over, else it only wakes.
use std::cell::UnsafeCell; use std::ptr::null_mut; use std::sync::atomic::{AtomicU32,Ordering::*};
use std::sync::{Mutex,Condvar,Arc}; use std::collections::VecDeque; use std::time::Instant;
extern "C" { fn syscall(n:i64,...)->i64; }
fn wait(a:&AtomicU32,v:u32){unsafe{syscall(202,a as *const _,128,v,0usize);}}
fn wake(a:*const AtomicU32){unsafe{syscall(202,a,129,1);}}
struct Node<T>{next:*mut Node<T>,word:AtomicU32,c:*const (),f:fn(*const (),&T)->bool}
struct Lock<T,const HAND:bool>{word:AtomicU32,list:UnsafeCell<(*mut Node<T>,*mut Node<T>)>,v:UnsafeCell<T>}
unsafe impl<T:Send,const H:bool> Sync for Lock<T,H>{} unsafe impl<T:Send,const H:bool> Send for Lock<T,H>{}
impl<T,const HAND:bool> Lock<T,HAND>{
 fn new(v:T)->Self{Lock{word:AtomicU32::new(0),list:UnsafeCell::new((null_mut(),null_mut())),v:UnsafeCell::new(v)}}
 fn take(&self){ if self.word.compare_exchange(0,1,Acquire,Relaxed).is_err(){ while self.word.swap(2,Acquire)!=0{wait(&self.word,2);} } }
 fn free(&self){ if self.word.swap(0,Release)==2{wake(&self.word);} }
 fn unlock(&self){unsafe{
   let l=&mut *self.list.get(); let mut prev=null_mut::<Node<T>>(); let mut n=l.0;
   while !n.is_null(){ if ((*n).f)((*n).c,&*self.v.get()) {
      let nx=(*n).next; if prev.is_null(){l.0=nx}else{(*prev).next=nx} if l.1==n{l.1=prev}
      let w=&raw const (*n).word;
      if HAND { (*w).store(1,Release); wake(w); return; }
      self.free(); (*w).store(1,Release); wake(w); return; }
     prev=n; n=(*n).next; }
   self.free(); }}
 fn when<C:Fn(&T)->bool,R>(&self,c:C,body:impl FnOnce(&mut T)->R)->R{unsafe{
   fn call<T,C:Fn(&T)->bool>(c:*const (),v:&T)->bool{unsafe{(*(c as *const C))(v)}}
   self.take();
   while !c(&*self.v.get()){
     let mut n=Node{next:null_mut(),word:AtomicU32::new(0),c:&c as *const C as *const (),f:call::<T,C>}; let p=&raw mut n;
     let l=&mut *self.list.get(); if l.1.is_null(){l.0=p}else{(*l.1).next=p} l.1=p;
     self.free();
     while (*p).word.load(Acquire)==0{wait(&(*p).word,0);}
     if HAND {break;} self.take();
   }
   let r=body(&mut *self.v.get()); self.unlock(); r }}
}
fn run(np:usize,nc:usize,cap:usize,n:usize,name:&str,push:Arc<dyn Fn(u64)+Send+Sync>,pop:Arc<dyn Fn()->u64+Send+Sync>){let _=cap;
 let t=Instant::now(); let mut h=vec![];
 for _ in 0..np{let f=push.clone();h.push(std::thread::spawn(move||{for i in 0..(n/np) as u64{f(i)}0}))}
 for _ in 0..nc{let f=pop.clone();h.push(std::thread::spawn(move||{(0..n/nc).map(|_|f()).sum::<u64>()}))}
 let s:u64=h.into_iter().map(|x|x.join().unwrap()).sum(); let m=(n/np) as u64; assert_eq!(s,np as u64*(m*(m-1)/2));
 println!("{np}P {nc}C cap {cap:4} {name:9} {:6.0} ns/item",t.elapsed().as_nanos() as f64/n as f64);}
fn mine<const H:bool>(np:usize,nc:usize,cap:usize,n:usize){let q=Arc::new(Lock::<VecDeque<u64>,H>::new(VecDeque::new()));let p=q.clone();
 run(np,nc,cap,n,if H{"hand over"}else{"wake only"},Arc::new(move|i|q.when(|v|v.len()<cap,|v|v.push_back(i))),Arc::new(move||p.when(|v|!v.is_empty(),|v|v.pop_front().unwrap())));}
fn cv(np:usize,nc:usize,cap:usize,n:usize){let q=Arc::new((Mutex::new(VecDeque::new()),Condvar::new(),Condvar::new()));let p=q.clone();
 run(np,nc,cap,n,"condvar",Arc::new(move|i|{let mut g=q.1.wait_while(q.0.lock().unwrap(),|v|v.len()>=cap).unwrap();g.push_back(i);drop(g);q.2.notify_one();}),
 Arc::new(move||{let mut g=p.2.wait_while(p.0.lock().unwrap(),|v:&mut VecDeque<u64>|v.is_empty()).unwrap();let r=g.pop_front().unwrap();drop(g);p.1.notify_one();r}));}
fn main(){for _ in 0..2{for (a,b,c,n) in [(1,1,1,200_000),(1,1,64,1_000_000),(2,2,64,1_000_000),(4,1,1024,1_000_000)]{cv(a,b,c,n);mine::<false>(a,b,c,n);mine::<true>(a,b,c,n);}}}
