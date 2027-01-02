H=open('/tmp/w10/cf/f/cmp.prvb').read().split('fn ask')[0]
X={
'two':('''trait Order<T: ?Discard> {
    open logic fn says(c: ModelOf<Self>, a: ModelOf<T>, b: ModelOf<T>) -> Prop;
    fn before(&self, a: &T, b: &T) -> (yes: bool) gives(@(yes === true <==> Self::says(self, a, b)));
}
fn ask<T, C: Order<T>>(c: C, v: &T, w: &T) -> bool { c.before(&v, &w) }
fn main() -> u32 { let (a, b) = (1u32, 2u32); if ask(|a, b| a < b, &a, &b) { 42 } else { 1 } }'''),
'gen':('''fn ask<T, C: Condition<T>>(c: C, v: &T) -> (r: bool) { c.holds(&v) }
struct W<T> { n: u32, t: T }
fn g<T: Discard>(w: &W<T>, k: u32) -> bool { ask([k] |w| w.n < k, &w) }
fn main() -> u32 { let w = W { n: 1, t: 2u8 }; if g(&w, 3) { 42 } else { w.t as u32 } }'''),
'user':('''fn ask<T, C: Condition<T>>(c: C, v: &T) -> (r: bool) gives(@(r === true <==> C::answer(c, v))) { c.holds(&v) }
fn need(n: u32) -> u32 needs(@(n < 9)) { n }
fn main() -> u32 { let n = 5u32; if ask(|v| v < 9, &n) { let _ = need(n); 42 } else { 1 } }'''),
'own':('''fn ask<T, C: Condition<T>>(c: C, v: &T) -> (r: bool) { c.holds(&v) }
struct K { at: u32, name: [u8; 2] }
fn main() -> u32 { let k = K { at: 3, name: [1, 2] }; let v = 7u32; if ask([k] |v| v > k.at, &v) { 42 } else { 1 } }'''),
'plain':('''trait One<T: ?Discard> { fn holds(&self, v: &T) -> bool; }
fn ask<T, C: One<T>>(c: C, v: &T) -> bool { c.holds(&v) }
fn main() -> u32 { let v = 7u32; if ask(|v| v >> 1 > 2, &v) { 42 } else { 1 } }'''),
'other':('''trait Odd<T: ?Discard> {
    open logic fn answer(c: ModelOf<Self>, v: ModelOf<T>) -> Prop;
    fn holds(&self, v: &T) -> (r: bool) gives(@(r === true ==> Self::answer(self, v)));
}
fn ask<T, C: Odd<T>>(c: C, v: &T) -> bool { c.holds(&v) }
fn main() -> u32 { let v = 7u32; if ask(|v| v > 2, &v) { 42 } else { 1 } }'''),
}
for k,x in X.items():
    h=H.replace('use std::logical::ModelOf;\ntrait Condition','use std::logical::ModelOf;\ntrait Condition')
    open(f'/tmp/w10/cf/f/x{k}.prvb','w').write(h.split('struct In')[0]+x+'\n')
