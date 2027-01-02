use std::{collections::{VecDeque,BinaryHeap},cmp::Reverse,time::Instant};
struct Rng(u64);impl Rng{fn next(&mut self)->f64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;(self.0>>11) as f64/(1u64<<53) as f64} fn exp(&mut self,m:f64)->f64{-m*(1.0-self.next()).ln()}}
// 8 threads, 10,000 fibers. Each wake needs 20 us, one in `rare` needs `long` us. Time in us.
fn sim(moves:bool,load:f64,rare:f64,long:f64,seed:u64)->(f64,f64,f64){
 let c=8usize;let mut r=Rng(seed);let mean=20.0*(1.0-rare)+long*rare;let gap=mean/(c as f64*load);let n=2_000_000;
 let mut q:Vec<VecDeque<(f64,f64)>>=vec![VecDeque::new();c];let mut idle=vec![true;c];
 let mut ends:BinaryHeap<(Reverse<u64>,usize)>=BinaryHeap::new();let mut t=0.0;let mut lat=Vec::with_capacity(n);let mut made=0;let mut next=r.exp(gap);
 loop{ let e=ends.peek().map(|x|x.0.0 as f64/1000.0);
  if made<n && e.map_or(true,|e|next<=e){t=next;made+=1;next=t+r.exp(gap);let home=(r.next()*10000.0) as usize%c;let w=if r.next()<rare{long}else{20.0};
    let on=if idle[home]{Some(home)}else if moves{(0..c).find(|&i|idle[i])}else{None};
    if let Some(i)=on{idle[i]=false;if w<long{lat.push(w)};ends.push((Reverse(((t+w)*1000.0) as u64),i));}else{q[home].push_back((t,w))}}
  else if let Some((e,i))=ends.pop(){t=e.0 as f64/1000.0;
    let from=if !q[i].is_empty(){Some(i)}else if moves{(0..c).filter(|&j|!q[j].is_empty()).min_by(|&a,&b|q[a][0].0.total_cmp(&q[b][0].0))}else{None};
    if let Some(j)=from{let (s,w)=q[j].pop_front().unwrap();if w<long{lat.push(t-s+w)};ends.push((Reverse(((t+w)*1000.0) as u64),i));}else{idle[i]=true}}
  else{break}}
 lat.sort_by(f64::total_cmp);let p=|x:f64|lat[(lat.len() as f64*x) as usize];(p(0.5),p(0.99),p(0.999))}
async fn pair(n:u32){let(a,mut b)=tokio::sync::mpsc::channel::<u32>(1);let(c,mut d)=tokio::sync::mpsc::channel::<u32>(1);
 let h=tokio::spawn(async move{while let Some(x)=b.recv().await{if c.send(x).await.is_err(){break}}});for i in 0..n{a.send(i).await.unwrap();d.recv().await.unwrap();}drop(a);h.await.unwrap();}
fn main(){
 println!("latency of a short wake in us (p50 p99 p99.9), 8 threads");
 for (load,rare,long) in [(0.5,0.0,20.0001),(0.5,0.001,5000.0),(0.5,0.001,1000.0),(0.8,0.001,1000.0)]{
  let s=sim(false,load,rare,long,7);let m=sim(true,load,rare,long,7);
  println!("load {load} long 1/{:.0} of {long:.0}us: stay {:.0} {:.0} {:.0} | move {:.0} {:.0} {:.0}",if rare>0.0{1.0/rare}else{0.0},s.0,s.1,s.2,m.0,m.1,m.2);}
 let n=300_000;for _ in 0..3{
  let r=tokio::runtime::Builder::new_current_thread().build().unwrap();let t=Instant::now();r.block_on(pair(n));let a=t.elapsed().as_nanos() as f64/(2*n) as f64;
  let r=tokio::runtime::Builder::new_multi_thread().worker_threads(4).build().unwrap();let t=Instant::now();r.block_on(async{let hs:Vec<_>=(0..64).map(|_|tokio::spawn(pair(n/16))).collect();for h in hs{h.await.unwrap()}});let b=t.elapsed().as_nanos() as f64*4.0/(2*64*(n/16)) as f64;
  let t=Instant::now();std::thread::scope(|s|{for _ in 0..4{s.spawn(||{let r=tokio::runtime::Builder::new_current_thread().build().unwrap();r.block_on(async{let hs:Vec<_>=(0..16).map(|_|tokio::spawn(pair(n/16))).collect();for h in hs{h.await.unwrap()}})});}});let c=t.elapsed().as_nanos() as f64*4.0/(2*64*(n/16)) as f64;
  println!("tokio ns per switch per core: alone {a:.0}, 4 threads moving {b:.0}, 4 threads staying {c:.0}");}
}
