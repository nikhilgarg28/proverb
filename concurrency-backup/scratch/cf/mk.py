H='''use std::logical::ModelOf;
trait Condition<T: ?Discard> {
    open logic fn answer(c: ModelOf<Self>, v: ModelOf<T>) -> Prop;
    fn holds(&self, v: &T) -> (r: bool) gives(@(r === true <==> Self::answer(self, v)));
}
fn ask<T, C: Condition<T>>(c: C, v: &T) -> (r: bool) { c.holds(&v) }
struct In { k: u32, on: bool }
struct S { len: u32, room: u32, stop: bool, x: In, b: u8 }
enum E { A, B(u32) }
const LIMIT: u32 = 7;
fn ready(s: &S) -> (r: bool) gives(@(r === true <==> s.len > 3)) { s.len > 3 }
fn two() -> (r: u32) gives(@(r === 2)) { 2 }
fn twice_room(s: &S, n: u32) -> (r: bool) gives(@(r === true <==> s.room < n)) { s.room < n }
fn same(s: &S) -> (r: bool) gives(@(r === s.stop)) { s.stop }
fn silent(s: &S) -> bool { s.len > 3 }
impl S { fn full(&self) -> (r: bool) gives(@(r === true <==> self.len >= self.room)) { self.len >= self.room } }
'''
F={
'cmp':'|v| v.len > 3','bool':'|v| v.stop','notb':'|v| !v.stop','and':'|v| v.len > 3 && !v.stop','or':'|v| v.len > 3 || v.stop',
'nest':'|v| v.x.k == 1 && v.x.on','beq':'|v| v.stop == v.x.on','bne':'|v| v.stop != (v.len > 3)','bmix':'|v| v.stop == (v.len > 3)',
'cap':'[n] |v| v.len < n','capb':'[_on] |v| v.stop == _on','caps':'[n, _on] |v| v.len < n && !_on',
'const':'|v| v.len < LIMIT','lit':'|v| true','if':'|v| if v.stop { v.len > 3 } else { v.room > 2 }',
'elif':'|v| if v.stop { true } else if v.len > 2 { v.room > 1 } else { false }',
'let':'|v| { let a = v.len; a > 3 }','let2':'|v| { let a = v.len; let b = a; b > 3 && a < v.room }',
'letsame':'|v| { let n = v.len; n > 3 }','ari':'|v| v.len < 100 && v.len + 1 < v.room','sub':'|v| v.len < v.room && v.room - v.len > 2',
'div':'|v| v.len / 2 > 3','rem':'|v| v.len % 2 == 0','cast':'|v| (v.len as u64) + (v.b as u64) < (v.room as u64)','castn':'|v| (v.len as u8) > 3',
'scast':'|v| (v.b as i32) > 3','call':'|v| ready(&v)','calln':'|v| !ready(&v) && v.len < two()','callb':'|v| twice_room(&v, 9)',
"samec":"|v| !same(&v)",
'callc':'[n] |v| twice_room(&v, n)','meth':'|v| v.full()','silent':'|v| silent(&v)','paren':'|v| (v.len > 3)','valif':'|v| (if v.stop { v.len } else { v.room }) > 5',
'chain':'|v| 1 < v.len < 9','shift':'|v| v.len >> 1 > 3','wrap':'|v| v.len.wrapping_add(1) > 3','sdiv':'|v| (v.b as i32) / 2 > 0 - 3','neg':'|v| (v.b as i32) > -3','blockarg':'|v| { let a = v.len < 9; a }','ret':'|v| { let (a, _) = (v.len, 2u32); a > 3 }',
'borrow':'[&n] |v| v.len < n','nocap':'|v| v.len < n','lit2':'|_| false',
}
G={'em':'|e| matches!(e, E::A)','emb':'|e| matches!(e, E::B(_))','emg':'|e| matches!(e, E::B(x) if x > 3)','emn':'|e| !matches!(e, E::A)','ema':'[n] |e| matches!(e, E::A) && n > 3',
'match':'|e| match e { E::A => true, E::B(x) => x > 3 }','iflet':'|e| if let E::B(x) = e { x > 3 } else { false }','matchc':'[n] |e| match e { E::A => false, E::B(x) => x > n }',
'shadow':'[n] |e| { let m = n; match e { E::A => false, E::B(n) => n > m } }'}
for D,v in ((F,'S { len: 5, room: 9, stop: false, x: In { k: 1, on: true }, b: 2 }'),(G,'E::B(4)')):
    for k,c in D.items():
        open(f'f/{k}.prvb','w').write(H+f'fn main() -> u32 {{\n    let n = 8u32;\n    let _on = false;\n    let v = {v};\n    if ask({c}, &v) {{ 42 }} else {{ n }}\n}}\n')
