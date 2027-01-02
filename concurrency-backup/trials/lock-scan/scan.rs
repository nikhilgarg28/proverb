// Rough: finds guards bound by `let g = x.lock()..` and what is called directly while they live.
use quote::ToTokens; use syn::visit::Visit; use syn::*; use std::collections::BTreeMap;
const LOCK: &[&str] = &["lock"]; // a Mutex; read()/write() with no arguments count as RwLock
fn lock_in(e: &Expr) -> bool { match e {
  Expr::MethodCall(m) => { let n = m.method.to_string();
    if (LOCK.contains(&n.as_str()) || n == "read" || n == "write") && m.args.is_empty() { return true }
    if ["unwrap","expect","unwrap_or_else","map_err","await"].contains(&n.as_str()) { return lock_in(&m.receiver) } false }
  Expr::Await(a) => lock_in(&a.base), Expr::Try(t) => lock_in(&t.expr), Expr::Paren(p) => lock_in(&p.expr), _ => false } }
#[derive(Default)] struct Inside { lock: Option<String>, condvar: Option<String>, wait: Option<String> }
impl<'a> Visit<'a> for Inside {
  fn visit_expr_closure(&mut self, _: &'a ExprClosure) {}
  fn visit_expr_async(&mut self, _: &'a ExprAsync) {}
  fn visit_item(&mut self, _: &'a Item) {}
  fn visit_expr_await(&mut self, a: &'a ExprAwait) { if !lock_in(&a.base) { self.wait.get_or_insert("await".into()); } visit::visit_expr_await(self, a) }
  fn visit_expr_method_call(&mut self, m: &'a ExprMethodCall) { let n = m.method.to_string();
    if (n=="lock"||n=="read"||n=="write") && m.args.is_empty() { self.lock.get_or_insert(n.clone()); }
    if ["wait","wait_while","wait_timeout","wait_for","wait_until","wait_timeout_while"].contains(&n.as_str()) && !m.args.is_empty() { self.condvar.get_or_insert(n.clone()); }
    if (n=="recv"||n=="join"||n=="recv_timeout"||n=="block_on"||n=="park") && (m.args.is_empty()||n=="block_on"||n=="recv_timeout") { self.wait.get_or_insert(n.clone()); }
    visit::visit_expr_method_call(self, m) }
  fn visit_expr_call(&mut self, c: &'a ExprCall) { let s=c.func.to_token_stream().to_string(); if s.ends_with("sleep")||s.ends_with("thread :: park") { self.wait.get_or_insert(s); } visit::visit_expr_call(self,c) }
}

use std::collections::{HashMap,HashSet};
// direct calls + direct waits of a body
#[derive(Default)] struct Body { waits: bool, calls: HashSet<String> }
impl<'a> Visit<'a> for Body {
  fn visit_expr_closure(&mut self, _: &'a ExprClosure) {} fn visit_expr_async(&mut self, _: &'a ExprAsync) {} fn visit_item(&mut self, _: &'a Item) {}
  fn visit_expr_await(&mut self, a:&'a ExprAwait){ self.waits=true; visit::visit_expr_await(self,a) }
  fn visit_expr_method_call(&mut self, m:&'a ExprMethodCall){ let n=m.method.to_string(); let z=m.args.is_empty();
    if ((n=="lock"||n=="read"||n=="write"||n=="recv"||n=="join"||n=="park")&&z)||n=="recv_timeout"||n=="block_on"||(n.starts_with("wait")&&!z) {self.waits=true}
    self.calls.insert(n); visit::visit_expr_method_call(self,m) }
  fn visit_expr_call(&mut self, c:&'a ExprCall){ if let Expr::Path(p)=&*c.func { if let Some(l)=p.path.segments.last(){ self.calls.insert(l.ident.to_string()); } } visit::visit_expr_call(self,c) }
}
fn test(a: &[Attribute]) -> bool { a.iter().any(|a| { let s=a.to_token_stream().to_string(); s.contains("test") && !s.contains("not (") }) }
fn name(p: &Pat) -> Option<String> { match p { Pat::Ident(i)=>Some(i.ident.to_string()), Pat::Type(t)=>name(&t.pat), _=>None } }
fn drops(s: &Stmt, g: &str) -> bool { let t=s.to_token_stream().to_string(); t.starts_with(&format!("drop ({g})"))||t.starts_with(&format!("mem :: drop ({g})")) }
#[derive(Default)] struct S { fns: HashMap<String,Vec<Body>>, guards: Vec<(String,Body)>, file: String }
impl S { fn add(&mut self, n:String, b:&Block){ let mut x=Body::default(); x.visit_block(b); self.fns.entry(n).or_default().push(x); } }
impl<'a> Visit<'a> for S {
  fn visit_item_mod(&mut self, m:&'a ItemMod){ if !test(&m.attrs){visit::visit_item_mod(self,m)} }
  fn visit_item_fn(&mut self, m:&'a ItemFn){ if !test(&m.attrs){ self.add(m.sig.ident.to_string(),&m.block); visit::visit_item_fn(self,m)} }
  fn visit_impl_item_fn(&mut self, m:&'a ImplItemFn){ self.add(m.sig.ident.to_string(),&m.block); visit::visit_impl_item_fn(self,m) }
  fn visit_block(&mut self, b:&'a Block){ for (i,s) in b.stmts.iter().enumerate(){ if let Stmt::Local(l)=s { if let (Some(g),Some(init))=(name(&l.pat),&l.init){ if g!="_"&&lock_in(&init.expr){
    let mut x=Body::default(); for t in &b.stmts[i+1..]{ if drops(t,&g){break} x.visit_stmt(t); } self.guards.push((format!("{}:{}",self.file,l.let_token.span.start().line),x)); }}}} visit::visit_block(self,b) }
}
fn rec(d:&std::path::Path,out:&mut Vec<std::path::PathBuf>){ for e in std::fs::read_dir(d).unwrap().flatten(){ let p=e.path(); if p.is_symlink(){continue} if p.is_dir(){ let n=p.file_name().unwrap().to_string_lossy().to_string(); if !["tests","benches","examples","target"].contains(&n.as_str()){rec(&p,out)} } else if p.extension().is_some_and(|x|x=="rs"){out.push(p)} } }
fn main(){ let _=BTreeMap::<u8,u8>::new(); let (mut n,mut d,mut ind)=(0,0,0); let mut m=(0,0,0);
  for c in std::fs::read_dir("/tmp/scan/crates").unwrap().flatten(){ let mut fs=vec![]; rec(&c.path(),&mut fs); let mut s=S::default();
    for f in fs { if f.file_name().unwrap().to_string_lossy().contains("test"){continue} let Ok(t)=std::fs::read_to_string(&f) else {continue}; let Ok(a)=parse_file(&t) else {continue}; s.file=f.strip_prefix("/tmp/scan/crates").unwrap().display().to_string(); s.visit_file(&a); }
    let mut w:HashSet<String>=s.fns.iter().filter(|(_,v)|v.len()==1&&v[0].waits).map(|(k,_)|k.clone()).collect();
    loop { let add:Vec<_>=s.fns.iter().filter(|(k,v)|v.len()==1&&!w.contains(*k)&&v[0].calls.iter().any(|c|w.contains(c))).map(|(k,_)|k.clone()).collect(); if add.is_empty(){break} w.extend(add); }
    let mx=c.file_name().to_string_lossy()=="matrix-sdk";
    for (at,b) in &s.guards { n+=1; if mx{m.0+=1} if b.waits {d+=1; if mx{m.1+=1}} else if let Some(h)=b.calls.iter().find(|c|w.contains(*c)) { ind+=1; if mx{m.2+=1} println!("{at} via {h}"); } } }
  println!("guards {n}, direct {d}, only through a call {ind}; matrix-sdk alone {m:?}"); }
