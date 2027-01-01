from pathlib import Path
import os,subprocess,re,tempfile
root=Path(__file__).resolve().parent
fixture=root/'inputs'
fixture.mkdir(exist_ok=True)
fixture.mkdir(exist_ok=True)
def quote(body):
 return '`impl Label for S { fn read(&self) -> u32 { '+body+' } }`'
for kind in ['direct','inactive','computed','unused']:
 for target,end in [('generated','a.read()'),('written','b.read()'),('constant','43u32'),('associated','A::read(&a)'),('inherent','c.read()')]:
  q=quote('helper()')
  if kind=='inactive':q='if true { '+quote('42u32')+' } else { '+q+' }'
  if kind=='computed':q='let _flag = true; '+q
  if kind=='unused':q=quote('42u32')
  src='''use std::macros::{Struct, Impl};
trait Label { fn read(&self) -> u32; }
derive Label using make;
macro fn make<S>(s: Struct<S>) -> Impl<S: Label> { '''+q+''' }
#[derive(Label)] struct A {}
struct B {}
impl Label for B { fn read(&self) -> u32 { 11u32 } }
struct C {}
impl C { fn read(&self) -> u32 { 13u32 } }
fn helper() -> u32 { middle() }
fn middle() -> u32 { later(A {}, B {}, C {}) }
fn later(a: A, b: B, c: C) -> u32 {
    '''+end+'''
}
'''
  (fixture/(kind+'-'+target+'.prvb')).write_text(src)
for kind in ['direct','inactive','unused']:
 src=(fixture/(kind+'-written.prvb')).read_text()
 for name,body in [('forward','inner(A {})'), ('safe','11u32')]:
  code=src.replace('11u32',body)+'fn inner(a: A) -> u32 { a.read() }\n'
  (fixture/(kind+'-override-'+name+'.prvb')).write_text(code)
for target in ['generated','written','constant','associated','inherent']:
 src=(fixture/('unused-'+target+'.prvb')).read_text()
 src+='''trait Extra { fn value(&self) -> u32; }
derive Extra using extra;
macro fn extra<S>(s: Struct<S>) -> Impl<S: Extra> {
    `impl Extra for S { fn value(&self) -> u32 { helper() } }`
}
'''
 (fixture/('extra-'+target+'.prvb')).write_text(src)
if __name__=='__main__':
 driver=Path(os.environ['DRIVER'])
 with tempfile.TemporaryDirectory() as tmp:
  p=Path(tmp)
  (p/'src').mkdir()
  (p/'Proverb.toml').write_text('[package]\nname = "app"\n')
  for f in sorted(fixture.glob('*.prvb')):
   (p/'src/lib.prvb').write_text(f.read_text())
   x=subprocess.run([driver,'check','--threads','1'],cwd=p,capture_output=True,text=True,env=dict(os.environ,PROVERB_DAEMON_IDLE='0',PROVERB_SYSROOT=str(driver.parent/'root'),PROVERB_CACHE_DIR=str(p/'cache'),PROVERB_KV_DIR=str(p/'kv')))
   errors=re.findall(r'error\[(P\d+)\]: (.*?)\n\s*--> .*?:(\d+):\d+',x.stderr)
   assert x.returncode==int(bool(errors)),x.stderr[:280]
   print(f.name,','.join(c+'@'+line for c,msg,line in errors) or 'ok','|','; '.join(m for c,m,l in errors),flush=True)
