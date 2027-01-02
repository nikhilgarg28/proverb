// Every interleaving of clone, downgrade, upgrade and drop of `Arc`/`Weak` on tiny counters that wrap.
// A count is tested after the step that raised it, as std::sync::own says; the process ends beyond half its range.
use std::collections::HashSet;
#[derive(Clone,Copy,PartialEq,Eq,Hash,PartialOrd,Ord)] struct T{s:u8,w:u8,pc:u8,v:u8}
#[derive(Clone,Copy,PartialEq,Eq,Hash)] struct S<const N:usize>{s:u8,w:u8,value:bool,block:bool,t:[T;N]}
fn run<const N:usize>(range:u8,limit:Option<u8>,exact:bool)->(usize,usize,Option<String>){
  let over=|old:u8|limit.map_or(false,|l|if exact{old==l}else{old>=l});
  let mut t=[T{s:0,w:0,pc:0,v:0};N]; t[0].s=1; // the group of owners has one weak unit
  let st=S{s:1,w:1,value:true,block:true,t}; let(mut seen,mut todo)=(HashSet::new(),vec![st]); seen.insert(st); let mut ends=0; let mut maxseen=0;
  while let Some(c)=todo.pop(){ maxseen=maxseen.max(c.s).max(c.w);
    let handles:u32=c.t.iter().map(|t|t.s as u32+(t.pc==1||t.pc==7)as u32).sum();
    if handles>0&&!c.value{return(seen.len(),ends,Some(format!("the value is dropped while {handles} owners remain (count {})",c.s)))}
    let weak:u32=c.t.iter().map(|t|t.w as u32+(t.pc==2)as u32).sum();
    if weak>0&&!c.block{return(seen.len(),ends,Some(format!("the block is freed while {weak} Weak remain")))}
    for i in 0..N{ let me=c.t[i]; let mut out:Vec<S<N>>=vec![];
      let touch=|o:&S<N>|o.block;
      macro_rules! go{($f:expr)=>{{let mut n=c;let f:&dyn Fn(&mut S<N>)=&$f;f(&mut n);out.push(n);}}}
      if me.pc==0{
        if me.s>0||me.w>0{ if !touch(&c){return(seen.len(),ends,Some("a step reaches a freed block".into()))} }
        // no more handles than would need more than twice the range, or the run without a test never ends
        if me.s>0&&handles<range as u32+2{ go!(|n|{n.t[i].v=n.s;n.s=(n.s+1)%range;n.t[i].pc=1}); }
        if me.s>0&&weak<3{ go!(|n|{n.t[i].v=n.w;n.w=(n.w+1)%range;n.t[i].pc=2}); }
        if me.w>0{ go!(|n|{n.t[i].v=n.s;n.t[i].pc=3}); go!(|n|{n.t[i].v=n.w;n.w=(n.w+range-1)%range;n.t[i].w-=1;n.t[i].pc=6}); }
        if me.s>0{ go!(|n|{n.t[i].v=n.s;n.s=(n.s+range-1)%range;n.t[i].s-=1;n.t[i].pc=4}); }
      } else if me.pc==1{ if over(me.v){ends+=1}else{go!(|n|{n.t[i]=T{s:me.s+1,w:me.w,pc:0,v:0}})} }
      else if me.pc==2{ if over(me.v){ends+=1}else{go!(|n|{n.t[i]=T{s:me.s,w:me.w+1,pc:0,v:0}})} }
      else if me.pc==3{ if me.v==0{go!(|n|{n.t[i].pc=0;n.t[i].v=0})}
        else if c.s==me.v&&handles<range as u32+2{ if over(me.v){ends+=1}else{go!(|n|{n.s=(n.s+1)%range;n.t[i]=T{s:me.s+1,w:me.w,pc:0,v:0}})} }
        else if c.s!=me.v {go!(|n|{n.t[i].v=n.s})} }
      else if me.pc==4{ if me.v==1{ if !c.value{return(seen.len(),ends,Some("the value is dropped twice".into()))} go!(|n|{n.value=false;n.t[i].pc=5}) }else{go!(|n|{n.t[i].pc=0;n.t[i].v=0})} }
      else if me.pc==5{ if !c.block{return(seen.len(),ends,Some("a step reaches a freed block".into()))} go!(|n|{n.t[i].v=n.w;n.w=(n.w+range-1)%range;n.t[i].pc=6}) }
      else if me.pc==6{ if me.v==1{ if !c.block{return(seen.len(),ends,Some("the block is freed twice".into()))} go!(|n|{n.block=false;n.t[i].pc=0;n.t[i].v=0}) }else{go!(|n|{n.t[i].pc=0;n.t[i].v=0})} }
      for n in out{ let n=n; if seen.insert(n){todo.push(n)}
        // handles may be given to other threads
      }
      if me.pc==0&&me.s>0{for j in 0..N{if j!=i&&c.t[j].pc==0{let mut n=c;n.t[i].s-=1;n.t[j].s+=1;if seen.insert(n){todo.push(n)}}}}
      if me.pc==0&&me.w>0{for j in 0..N{if j!=i&&c.t[j].pc==0{let mut n=c;n.t[i].w-=1;n.t[j].w+=1;if seen.insert(n){todo.push(n)}}}}
    } }
  (seen.len(),ends,None)}
fn show(what:&str,r:(usize,usize,Option<String>)){println!("{what:<62} {:>9} states, process ended in {:>7}: {}",r.0,r.1,r.2.unwrap_or("nothing wrong".into()))}
fn main(){
  show("3 threads, counts to 7, tested at 4 (4 + 3 < 8)",run::<3>(8,Some(4),false));
  show("2 threads, counts to 7, tested at 4",run::<2>(8,Some(4),false));
  show("2 threads, counts to 3, tested at 2 (2 + 2 = 4, too few)",run::<2>(4,Some(2),false));
  show("2 threads, counts to 7, tested for equal to 4 only",run::<2>(8,Some(4),true));
  show("2 threads, counts to 7, no test",run::<2>(8,None,false));}
