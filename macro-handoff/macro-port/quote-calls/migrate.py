"""Repeatable source edits to the frozen RFC 0016 packages. No compiler output is used here."""
from run import original, updated, source, here, sha
import json,re

corpus=sorted(original.glob("*.json"))
assert len(corpus)==204
assert {p.name:sha(p.read_bytes()) for p in corpus}==source(here/'frozen.json')

def imports(s):
    match=re.search(r"^use std::macros::\{([^};]+)\};\n",s,re.M)
    if not match:return s
    rest=s[:match.start()]+s[match.end():]
    names=[n.strip() for n in match[1].split(',')]
    for n in ['Name','FieldOf','Trait','concat']:
        if n not in names:names.append(n)
    used=[n for n in names if re.search(r'\b'+n+r'\b',rest)]
    if not used:return rest
    names=used[0] if len(used)==1 else '{'+', '.join(used)+'}'
    return s[:match.start()]+'use std::macros::'+names+';\n'+s[match.end():]

def migrate(i,s):
    # Current scoping, generics, template delimiters and receiver spelling.
    s=s.replace("mut self, v: ","self, v: ").replace("{ self.$slot = Some(v); self }","{ let mut next = self; next.$slot = Some(v); next }")
    s=s.replace("{ self.$f = v; self }","{ let mut next = self; next.$f = v; next }")
    s=s.replace('sz::<S>()','sz<S>()').replace('$body true }','$body; true }').replace('#[derive(view_a)]\n#[derive(view_b)]','#[derive(view_a, view_b)]')
    if i==39:
        s='trait Count { fn count(&self) -> usize; }\nstruct Item {}\nderive impl Count for Item { fn count(&self) -> usize { 1usize } }\n'
    if i==42:
        # Use a trait with no associated items so ownership is the sole issue.
        s='use dep::Describe;\nuse std::macros::{Struct, Impl};\nmacro fn describe<S>(s: Struct<S>) -> Impl<S: Describe> {\n    `impl Describe for S { fn describe(&self) -> u32 { 1u32 } }`\n}\nderive Describe using describe;\n'
    if i==182:
        s=s.replace('trusted fn clock() -> u64;', 'trusted "clock boundary" fn clock() -> u64 { 42u64 }')
    if 'size_of<' in s and 'std::mem' not in s:s='use std::mem::size_of;\n'+s
    if i==191:s=s.replace('spin(n + 1)','spin(n)')
    if i in [102,103]:s=re.sub(r'\{ spend\(([tu])\); \}',r'{ let _ = spend(\1); }',s)
    # These examples observe binding, not integer overflow. Keep every evaluation
    # and operator's operand order. Use explicitly total integer operations.
    if i in [4,18,110,111,165,201]:s=s.replace('x * x','x.wrapping_mul(x)')
    if i==110:s=s.replace('square!(x + 1) + x','square!(x.wrapping_add(1i64)).wrapping_add(x)')
    if i==37:s=s.replace('$e + base()','$e.wrapping_add(base())')
    if i==32:s=s.replace('$e + $(n + 1u32)','$e.wrapping_add($n)')
    if i==2:s=s.replace('tmp + 1','tmp')
    if i in [10,143,168]:s=s.replace('$e + $e','$e.wrapping_add($e)')
    if i==55:s=s.replace('$inner + $kept','$inner | $kept')
    if i==163:s=s.replace('$e + n','$e | n')
    if i==112:
        s=s.replace('let n = args.len() as u32;', 'let n = if args.is_empty() { 0u32 } else { 1u32 };').replace('$e * $n','$e | $n')
    s=s.replace('n = n + self.$f.len();','n = n.wrapping_add(self.$f.len());')
    s=s.replace('total = total + $me.$f.len();','total = total.wrapping_add($me.$f.len());')
    s=s.replace('$out = $out + Show::show(&$b).len();','$out = $out.wrapping_add(Show::show(&$b).len());')
    # Current model syntax, checked proof bodies and snapshot types.
    s=re.sub(r'#\[derive\(Model, ([^)]+)\)\]\n#\[model\(derive\(PartialEquiv, Equiv\)\)\]',r'#[derive(Model(derive(PartialEquiv, Equiv)), \1)]',s)
    if 'impl Model for Meters' in s:
        s=s.replace('type M = Nat;', 'type M = Snap<u32>;').replace('logic fn model(self) -> Nat { self.raw as Nat * 1000 }','logic fn model(s: Snap<Self>) -> Snap<u32> { s.raw }')
        s='use std::logical::{Model, Snap};\n'+s
    if 'same_nil' in s:
        s=s.replace('{ .. }','{ _ }')
    if i in [47,48,49,146,200]:
        if 'use std::logical::{Model, Snap};' not in s:s='use std::logical::Model;\n'+s
    if i in [48,200] and 'impl Same for u32' not in s:
        s=s.replace('derive Same using same;', 'impl Same for u32 {\n    fn same(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) { *self == *other }\n}\n\nderive Same using same;')
    # Accepted current scalar option carriers. Keep equality tests separate.
    if i!=109:
        s=s.replace('Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural','Copy, Literal')
        s=s.replace('Copy, PartialEq, Eq, Literal, Structural','Copy, Literal')
    if 'Model(derive(PartialEquiv, Equiv))' in s:
        s='use std::logical::{PartialEquiv, Equiv};\n'+s
    if i in [14,38,41,43,45,77,82,87,122,130,148,152,166,183]:
        s=s.replace('Static<str>','&str')
    if i in [26,105,144]:s=s.replace('Static<str>','Name')
    if i==79:
        s=s.replace('fn text_of(e: Expr) -> Static<str> { e.source }','fn text_of(e: Expr) -> bool { e.source == "1 + 2" }').replace("Static<str>","bool")
    if i in [57,162]:
        s='fn report(message: &str) {}\n'+s.replace('panic(', 'report(')
    if i==187:s=s.replace('name: Static<str>', 'name: bool')
    if i==160:s=s.replace('name: String','name: u32')
    if i==198:s=s.replace('Vec<u32>', 'Vec<u32, Malloc>')
    # No reference-typed fields. Use scalar option values where the contract
    # tests option selection, retaining the actual string when the test needs it.
    if i in [44,132,133,139,157,192]:
        s=s.replace('Static<str>','bool').replace('"get_"','true')
        s=s.replace('Name::of(p)', 'if p { "get_" } else { "read_" }').replace('Name::of(o.prefix)', 'if o.prefix { "get_" } else { "read_" }')
        s=s.replace('Name::of(prefix_of(&o))','if prefix_of(&o) { "get_" } else { "read_" }')
    if i in [12,52,124]:
        s=s.replace('to: Static<str>', 'to: u32').replace('to: "id"', 'to: 1u32').replace('to: "uid"', 'to: 2u32').replace('to: "y"', 'to: 1u32')
        s=s.replace('Name::of(r.to)','if r.to == 1u32 { Name::of("id") } else { f.name }')
    if i==13:
        s=s.replace('to: Static<str>', 'to: u32').replace('to: "id"', 'to: 1u32').replace('name: Static<str>', 'name: u32').replace('unwrap_or(f.name)','unwrap_or(0u32)').replace('Static<str>','u32')
    # A final struct formal is an options record under macro.use.options.
    # Keep the splice of the whole Literal record and name the arguments.
    if i==108:s=s.replace('limits!(Limits { lo: 1u32, hi: 9u32 })','limits!(lo = 1u32, hi = 9u32)')
    if i==109:s=s.replace('Static<[Static<str>]>','[Static<str>; 2]')
    # Discard distractions independent of the cited rule.
    s=s.replace("$body $ok","$body; $ok").replace("$adds total","$adds; total").replace("$calls\n","$calls;\n")
    if i==5:
        s='use std::macros::ConstArray;\nstruct State { names: ConstArray<u32> }\n'
    if i==26:s=s.replace('`$name: u32,`','Fields::new()')
    if i in (56,121,129):
        # Retain expected-type flow and the collected arguments. Vec's
        # allocation protocol is unrelated to each of these three rules.
        call=s.split('fn f() -> Vec<u8> { ')[-1].split(' }')[0].replace('vec!','first!')
        s="""use std::macros::{ConstArray, Expr};
macro fn first<T>(..elems: ConstArray<Expr<T>>) -> Expr<Option<T>> {
    match elems.get(0usize) {
        Some(x) => `Some($x)`,
        None => `None`,
    }
}

fn f() -> Option<u8> { """+call+" }\n"
    if i==136:
        s="""use std::macros::{ConstArray, Expr};
#[derive(Copy, Literal)]
struct VecOpts { cap: usize }

macro fn within(..elems: ConstArray<Expr<u32>>, o: VecOpts) -> Expr<bool> {
    if elems.len() <= o.cap { `true` } else { `false` }
}
fn f() -> bool { within!(1u32, 2u32, 3u32, cap = 16usize) }
"""
    if i==57:s=s.replace('report($(concat("check failed: ", Name::of(cond.source))));','report(&$(concat("check failed: ", Name::of(cond.source))));')
    if i==89:s=s.replace('duplicate(f: Fn)', 'duplicate(name: Name, f: Fn)').replace('duplicate!(one)','duplicate!("sibling", one)')
    if i==106:
        s="""use std::macros::{Expr, Var};
macro fn each(xs: Expr<u32>, body: Expr<()>) -> Expr<()> {
    let item: Var<u32> = Var::new("n");
    `{ let $item = $xs; $body }`
}

fn f(nums: u32) -> u32 {
    let mut total = 0u32;
    each!(nums, { total = total | n; });
    total
}
"""
    if i==117:
        s='use std::macros::{Struct, Impl};\nmacro fn builder<S>(s: Struct<S>) -> Struct { `struct $(concat(s.name, "View")) {}` }\nstruct P { #[builder] x: u32 }\n'
    if i==148:
        # A name is borrowed in this edition and cannot be returned beside
        # a value. Pass both original splices to the observer in order.
        s=s.replace("(&str, usize)", "(usize, usize)")
        s=s.replace("($(s.name), $(s.fields.len()))","observe(&$(s.name), $(s.fields.len()))")
        s=s.replace("fn f()", "fn observe(name: &str, count: usize) -> (usize, usize) { (name.len(), count) }\nfn f()")
    if i==156:s=s.replace('`true`','`0u32`')
    if i==162:
        s=s.replace(' /* always */ true ', '(// always\n        true)').replace('report("check failed")','report(&"check failed")')
    if i==173:s=s.replace('let e: Expr<u32>', 'let e: u32')
    if i==178:
        s='use std::macros::Expr as Code;\n'
    if i==193:s=s.replace('let _mine = &self.$f; ', '')
    if i==55: s+="fn use_it(t: i64) -> i64 { leak!(t) }\n"
    s=s.replace('*self == *other', 'self == other')
    s=s.replace('a.same(b)', 'a.same(&b)')
    if i==155:
        # RFC 0090 requires an allocator and RFC 0049 keeps Box linear.
        for name in ('A','B','T'):
            s=s.replace('Box<'+name+'>','Box<'+name+', Malloc>')
        s=s.replace('#[derive(Same)]','#[derive(!Discard, Same)]')
        s=s.replace('same<S>','same<S: ?Discard>').replace('T: Same','T: ?Discard + Same')
    return imports(s)

def main():
    from review import reviewed
    expectations=reviewed()
    for i,p in enumerate(corpus):
        x=source(p)
        for path,text in list(x['files'].items()):
            if path.endswith('.prvb'): x['files'][path]=migrate(i,text)
        if i==42:
            other=source(corpus[118])
            x['files'].update({k:v for k,v in other['files'].items() if k.endswith('.toml')})
            x['files']['app/src/lib.prvb']=x['files'].pop('app/main.prvb')
            x['error']['path']='app/src/lib.prvb'
            x["unparsed"]={"app/src/lib.prvb":"RFC 0016 macro declaration syntax awaits implementation on main."}
            x['files']['dep/src/lib.prvb']='pub trait Describe { fn describe(&self) -> u32; }\n'
            x['error']['contains']='derive Describe is written in the package that declares Describe'
        if i in (26,178):x.pop("unparsed",None)
        if p.name in expectations:
            x["error"]["contains"]=expectations[p.name]["contains"]
        (updated/p.name).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
if __name__=="__main__":main()
