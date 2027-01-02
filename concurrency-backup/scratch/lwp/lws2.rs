// Bounded queue, producers and consumers: std Mutex+Condvar against a lock whose
// unlocker checks the sleepers' conditions. HAND=true hands the lock over, else it only wakes.
use std::cell::UnsafeCell; use std::ptr::null_mut; use std::sync::atomic::{AtomicU32,Ordering::*};
use std::sync::Arc;
extern "C" { fn syscall(n:i64,...)->i64; }
fn wait(a:&AtomicU32,v:u32){unsafe{syscall(202,a as *const _,128,v,0usize);}}
fn wake(a:*const AtomicU32){unsafe{syscall(202,a,129,1);}}
// One pointer in the lock: to the last entry of a ring, oldest next to it. A chosen entry keeps its place, its word
// is set under the lock, and its own thread takes it out. The wake uses only the word's address.
struct Node<T>{next:*mut Node<T>,prev:*mut Node<T>,word:AtomicU32,c:*const (),f:fn(*const (),&T)->bool}
struct Lock<T,const HAND:bool>{word:AtomicU32,last:UnsafeCell<*mut Node<T>>,v:UnsafeCell<T>}
unsafe impl<T:Send,const H:bool> Sync for Lock<T,H>{} unsafe impl<T:Send,const H:bool> Send for Lock<T,H>{}
impl<T,const HAND:bool> Lock<T,HAND>{
 fn new(v:T)->Self{Lock{word:AtomicU32::new(0),last:UnsafeCell::new(null_mut()),v:UnsafeCell::new(v)}}
 fn take(&self){ if self.word.compare_exchange(0,1,Acquire,Relaxed).is_err(){ let mut i=0; while i<100&&self.word.load(Relaxed)==1{std::hint::spin_loop();i+=1} if self.word.compare_exchange(0,1,Acquire,Relaxed).is_ok(){return} while self.word.swap(2,Acquire)!=0{wait(&self.word,2);} } }
 fn free(&self){ if self.word.swap(0,Release)==2{wake(&self.word);} }
 fn unlock(&self){unsafe{
   let last=*self.last.get(); let mut hit=null_mut::<Node<T>>();
   if !last.is_null(){ let mut n=(*last).next;
     loop{ if (*n).word.load(Relaxed)==0 && ((*n).f)((*n).c,&*self.v.get()){(*n).word.store(1,Release);hit=n;break}
       if n==last{break} n=(*n).next; } }
   self.free(); if !hit.is_null(){wake(&raw const (*hit).word);} }}
 fn when<C:Fn(&T)->bool,R>(&self,c:C,body:impl FnOnce(&mut T)->R)->R{unsafe{
   fn call<T,C:Fn(&T)->bool>(c:*const (),v:&T)->bool{unsafe{(*(c as *const C))(v)}}
   self.take();
   if !c(&*self.v.get()){
     let mut n=Node{next:null_mut(),prev:null_mut(),word:AtomicU32::new(0),c:&c as *const C as *const (),f:call::<T,C>}; let p=&raw mut n;
     let l=self.last.get(); if (*l).is_null(){(*p).next=p;(*p).prev=p}else{let a=*l;let f=(*a).next;(*p).next=f;(*p).prev=a;(*a).next=p;(*f).prev=p} *l=p;
     loop{ self.free(); let mut i=0; while i<100&&(*p).word.load(Relaxed)==0{std::hint::spin_loop();i+=1} while (*p).word.load(Acquire)==0{wait(&(*p).word,0);} self.take();
       if c(&*self.v.get()){break} (*p).word.store(0,Relaxed); }
     let l=self.last.get(); if (*p).next==p{*l=null_mut()}else{let(a,b)=((*p).prev,(*p).next);(*a).next=b;(*b).prev=a;if *l==p{*l=a}}
   }
   let r=body(&mut *self.v.get()); self.unlock(); r }}
}

struct Line{len:u32,out:u32}
fn main(){let a:Vec<u32>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();let (lim,times)=(a[0],a[1]);
let s=Arc::new(Lock::<Line,false>::new(Line{len:0,out:0}));
let hs:Vec<_>=(0..4).map(|i|{let s=s.clone();std::thread::spawn(move||for _ in 0..times{
 if i%2==0{s.when(|q|q.len<lim,|q|q.len+=1)}else{s.when(|q|q.len>0,|q|{q.len-=1;q.out+=1})}})}).collect();for h in hs{h.join().unwrap()}
std::process::exit(if s.when(|_|true,|q|q.out)==2*times{42}else{1})}
