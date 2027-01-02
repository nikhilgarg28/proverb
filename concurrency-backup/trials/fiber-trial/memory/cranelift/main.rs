use cranelift_codegen::{isa,settings::{self,Configurable},Context,control::ControlPlane};use cranelift_module::*;use cranelift_object::*;
fn main(){let a:Vec<String>=std::env::args().collect();let text=std::fs::read_to_string(&a[1]).unwrap();let mut fns=cranelift_reader::parse_functions(&text).unwrap();fns.sort_by_key(|f|f.name.get_user().unwrap().index);
let mut f=settings::builder();f.set("opt_level","speed").unwrap();f.set("is_pic","true").unwrap();f.set("preserve_frame_pointers","true").unwrap();let flags=settings::Flags::new(f);
let isa=isa::lookup_by_name(&a[2]).unwrap().finish(flags).unwrap();
if a[3]=="asm"{for f in fns{let n=f.name.clone();let mut c=Context::for_function(f);c.set_disasm(true);let r=c.compile(&*isa,&mut ControlPlane::default()).unwrap();println!("{}\n{}",n,r.vcode.as_ref().unwrap());}return}
let mut m=ObjectModule::new(ObjectBuilder::new(isa,"p",default_libcall_names()).unwrap());
let names=["cut_done","cut_wait","c3b","c3","c2b","c2","c1b","c1","c0b","c0","go"];
let ids:Vec<_>=fns.iter().zip(names).map(|(f,n)|m.declare_function(&format!("cl_{n}"),Linkage::Export,&f.signature).unwrap()).collect();
for(f,id)in fns.into_iter().zip(ids){let mut c=Context::for_function(f);m.define_function(id,&mut c).unwrap();}
std::fs::write(&a[3],m.finish().emit().unwrap()).unwrap();}
