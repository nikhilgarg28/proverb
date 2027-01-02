// Rough: for every lock taken while another guard lives in the same block, where does the second lock come from?
// "through" = its expression mentions something made from the first guard; "beside" = it doesn't.
use quote::ToTokens; use syn::visit::Visit; use syn::*; use std::collections::HashSet; use proc_macro2::{TokenStream,TokenTree};
fn is_lock(m:&ExprMethodCall)->bool{ let n=m.method.to_string(); (n=="lock"||n=="read"||n=="write"||n=="upgradable_read")&&m.args.is_empty() }
fn lock_of(e:&Expr)->Option<&Expr>{ match e { Expr::MethodCall(m)=>{ if is_lock(m){return Some(&m.receiver)} if ["unwrap","expect","unwrap_or_else","map_err","await"].contains(&m.method.to_string().as_str()){return lock_of(&m.receiver)} None }
  Expr::Await(a)=>lock_of(&a.base), Expr::Try(t)=>lock_of(&t.expr), Expr::Paren(p)=>lock_of(&p.expr), _=>None } }
fn ids(t:TokenStream,o:&mut HashSet<String>){ for x in t { match x { TokenTree::Ident(i)=>{o.insert(i.to_string());} TokenTree::Group(g)=>ids(g.stream(),o), _=>{} } } }
fn mentions(t:TokenStream,s:&HashSet<String>)->bool{ let mut o=HashSet::new(); ids(t,&mut o); o.iter().any(|x|s.contains(x)) }
fn test(a:&[Attribute])->bool{ a.iter().any(|a|{let s=a.to_token_stream().to_string(); s.contains("test")&&!s.contains("not (")}) }
fn name(p:&Pat)->Option<String>{ match p { Pat::Ident(i)=>Some(i.ident.to_string()), Pat::Type(t)=>name(&t.pat), _=>None } }
struct In { taint:HashSet<String>, found:Vec<(usize,String,bool)> }
impl In { fn pat(&mut self,p:&Pat){ let mut o=HashSet::new(); struct V<'a>(&'a mut HashSet<String>); impl<'a,'b> Visit<'b> for V<'a>{ fn visit_pat_ident(&mut self,i:&'b PatIdent){ self.0.insert(i.ident.to_string()); visit::visit_pat_ident(self,i)} } V(&mut o).visit_pat(p); self.taint.extend(o); } }
impl<'a> Visit<'a> for In {
  fn visit_item(&mut self,_:&'a Item){} fn visit_expr_async(&mut self,_:&'a ExprAsync){}
  fn visit_local(&mut self,l:&'a Local){ if let Some(i)=&l.init { if mentions(i.expr.to_token_stream(),&self.taint){ self.pat(&l.pat) } } visit::visit_local(self,l) }
  fn visit_expr_let(&mut self,l:&'a ExprLet){ if mentions(l.expr.to_token_stream(),&self.taint){ self.pat(&l.pat) } visit::visit_expr_let(self,l) }
  fn visit_expr_for_loop(&mut self,l:&'a ExprForLoop){ if mentions(l.expr.to_token_stream(),&self.taint){ self.pat(&l.pat) } visit::visit_expr_for_loop(self,l) }
  fn visit_expr_match(&mut self,l:&'a ExprMatch){ if mentions(l.expr.to_token_stream(),&self.taint){ for a in &l.arms{ self.pat(&a.pat) } } visit::visit_expr_match(self,l) }
  fn visit_expr_method_call(&mut self,m:&'a ExprMethodCall){
    if is_lock(m){ let t=m.receiver.to_token_stream(); let th=mentions(t.clone(),&self.taint); self.found.push((m.method.span().start().line,t.to_string(),th)); }
    if mentions(m.receiver.to_token_stream(),&self.taint){ for a in &m.args { if let Expr::Closure(c)=a { for p in &c.inputs { self.pat(p) } } } }
    visit::visit_expr_method_call(self,m) }
}
struct S { file:String, out:Vec<(String,String,String,bool,bool)> }
fn drops(s:&Stmt,g:&str)->bool{ let t=s.to_token_stream().to_string(); t.starts_with(&format!("drop ({g})"))||t.starts_with(&format!("mem :: drop ({g})")) }
impl<'a> Visit<'a> for S {
  fn visit_item_mod(&mut self,m:&'a ItemMod){ if !test(&m.attrs){visit::visit_item_mod(self,m)} }
  fn visit_item_fn(&mut self,m:&'a ItemFn){ if !test(&m.attrs){visit::visit_item_fn(self,m)} }
  fn visit_block(&mut self,b:&'a Block){ for (i,s) in b.stmts.iter().enumerate(){ if let Stmt::Local(l)=s { if let (Some(g),Some(init))=(name(&l.pat),&l.init){ if g!="_" { if let Some(r)=lock_of(&init.expr){
    let mut x=In{taint:[g.clone()].into(),found:vec![]}; for t in &b.stmts[i+1..]{ if drops(t,&g){break} x.visit_stmt(t); }
    // straight after: only other plain lets between the two locks
    let next = b.stmts.get(i+1).is_some_and(|t| matches!(t,Stmt::Local(l) if l.init.as_ref().is_some_and(|i|lock_of(&i.expr).is_some())));
    for (ln,t,th) in x.found { self.out.push((format!("{}:{}",self.file,ln),r.to_token_stream().to_string(),t,th,next)); } }}}}} visit::visit_block(self,b) }
}
fn rec(d:&std::path::Path,out:&mut Vec<std::path::PathBuf>){ for e in std::fs::read_dir(d).unwrap().flatten(){ let p=e.path(); if p.is_symlink(){continue} if p.is_dir(){ let n=p.file_name().unwrap().to_string_lossy().to_string(); if !["tests","benches","examples","target"].contains(&n.as_str()){rec(&p,out)} } else if p.extension().is_some_and(|x|x=="rs"){out.push(p)} } }
fn main(){ let mut all=vec![]; for c in std::fs::read_dir("/tmp/scan/crates").unwrap().flatten(){ let mut fs=vec![]; rec(&c.path(),&mut fs); let mut s=S{file:String::new(),out:vec![]};
  for f in fs { if f.file_name().unwrap().to_string_lossy().contains("test"){continue} let Ok(t)=std::fs::read_to_string(&f) else{continue}; let Ok(a)=parse_file(&t) else{continue}; s.file=f.strip_prefix("/tmp/scan/crates").unwrap().display().to_string(); s.visit_file(&a); } all.append(&mut s.out); }
  let mut seen=HashSet::new(); all.retain(|x|seen.insert(x.0.clone()));
  let th=all.iter().filter(|x|x.3).count(); let nx=all.iter().filter(|x|!x.3&&x.4).count();
  println!("pairs {} | second found through the first {} | beside it {} (of these taken one right after the other {})",all.len(),th,all.len()-th,nx);
  for (a,o,i,t,n) in all { println!("{}\t{}\t{}\t{}",if t{"through"}else if n{"beside-next"}else{"beside"},a.split('/').skip(1).collect::<Vec<_>>().join("/"),o,i); } }
