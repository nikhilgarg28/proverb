import re
p='/tmp/gen49/t49.py'; s=open(p).read()
def cut(topic,name):
    global s
    m=re.search(r'\('+topic+r',"'+re.escape(name)+r'".*?\n(?=\([PD],"|# ----|\]\n)',s,re.S); assert m,name
    s=s[:m.start()]+s[m.end():]
cut('P','mut-tuple-of-ambient')
for n in ('malloc-vector-is-discard','generic-element-is-discard','recursive-type-is-discard','derive-recursive','box-of-file'): cut('D',n)
new='''(D,"malloc-vector-as-discard","reject","May an unmarked type parameter be a vector over `Malloc`?","values.drop.discard mem.containers.drop",\'\'\'
fn first<T>(a: T, b: T) -> T { a }
pub fn client(v: Vec<u8, Malloc>, w: Vec<u8, Malloc>) -> Vec<u8, Malloc> needs(&mut Malloc) { first(v, w) }
\'\'\',"is not `Discard`"),
(D,"tuple-dropped","accept","Are a tuple and an array dropped where what their components need is held?","values.drop.discard values.drop.call",J+EN+\'\'\'
pub fn pair(p: (Entry, u32)) needs(&mut Journal) {}
pub fn both(p: [Entry; 2]) needs(&mut Journal) {}
\'\'\'),
(D,"tuple-of-linear","reject","Is a tuple with a linear component linear?","values.drop.discard",SEAL+\'\'\'
pub fn lose(p: (Seal, u32)) {}
\'\'\',"cannot be discarded"),
(D,"closure-dropped","accept","Is a closure dropped where what its captures need is held?","values.drop.discard",J+EN+\'\'\'
pub fn client(e: Entry) needs(&mut Journal) { let f = [e] || e.n; }
\'\'\'),
(D,"closure-capture-not-held","reject","Is a closure rejected where what a capture's drop needs is not held?","values.drop.discard values.drop.call",J+EN+\'\'\'
pub fn client(e: Entry) { let f = [e] || e.n; }
\'\'\',"is dropped here and its `drop` needs `&mut Journal`"),
'''
a=s.index('# ---- fields, derive'); s=s[:a]+new+s[a:]
new2='''(D,"derive-recursive","accept","May a type that contains itself through a vector derive its Drop?","values.drop.derive mem.containers.drop",\'\'\'
#[derive(Drop)]
pub struct Tree { value: u32, kids: Vec<Tree, Malloc> }
pub fn cut(t: Tree) needs(&mut Malloc) {}
\'\'\'),
(D,"derive-mutually-recursive","accept","May types that contain each other derive their Drop?","values.drop.derive",\'\'\'
#[derive(Drop)]
pub struct Block { body: Vec<Stmt, Malloc> }
#[derive(Drop)]
pub enum Stmt { Do(Block), Stop }
pub fn cut(b: Block, s: Stmt) needs(&mut Malloc) {}
\'\'\'),
(D,"derive-linear-field","reject","Is a derived Drop rejected when a field is linear?","values.drop.derive",SEAL+\'\'\'
#[derive(Drop)]
pub struct Vault { seal: Seal }
\'\'\',"cannot be discarded"),
'''
a=s.index('(D,"recursive-written-drop"'); s=s[:a]+new2+s[a:]
new3='''(D,"vector-over-any-allocator","accept","May generic code drop a vector over any allocator where it lists what that needs?","mem.containers.drop values.drop.param",\'\'\'
fn first<T: ?Discard + Drop<Gives = ()>>(a: T, b: T) -> T needs(&T::Needs, &mut T::NeedsMut) { a }
pub fn plain(v: Vec<u8, Malloc>, w: Vec<u8, Malloc>) -> Vec<u8, Malloc> needs(&mut Malloc) { first(v, w) }
pub fn arena<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>, w: Vec<u8, Arena<k, Malloc>>) -> Vec<u8, Arena<k, Malloc>>
    needs(&mut Arena<k, Malloc>) { first(v, w) }
\'\'\'),
(D,"vector-without-its-arena","reject","Is a vector dropped where its arena is not in scope?","mem.containers.drop",\'\'\'
pub fn lose<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>) needs(&mut Malloc) {}
\'\'\',"is dropped here and its `drop` needs `&mut Arena"),
(D,"box-of-file","accept","Does dropping a box need what the drop of its value needs?","mem.containers.drop",FI+\'\'\'
pub fn close(b: Box<File, Malloc>) needs(&Globals, &Abort, &mut Malloc) {}
\'\'\'),
'''
a=s.index('(D,"arena-vectors-in-a-vector"'); s=s[:a]+new3+s[a:]
s=s.replace("pub fn lose(v: Vec<Ticket, Malloc>) {}","pub fn lose(v: Vec<Ticket, Malloc>) needs(&mut Malloc) {}").replace("pub fn close(b: Box<File, Malloc>) {}","pub fn close(b: Box<File, Malloc>) needs(&mut Malloc) {}")
open(p,'w').write(s)
