# a slice of std, with the hidden permission written out (live=True) or left out
import sys
def slice_(live, i=''):
    n=lambda t: f' needs(&{t})' if live else ''
    N=lambda t: f' needs(l: &{t})' if live else ''
    L=lambda x: f' # (&{x})' if live else ''
    lv=lambda s: s if live else ''
    S='<Self as Lives>::Live'
    sup=lv(' + Lives'); T='?Send'+lv(' + Lives')
    life='<z: Lifetime>' if live else ''; at='<z>' if live else ''
    ref='Ref<z, u32>' if live else 'u32'; get='self.r.get()' if live else 'self.r'
    al='Alive<z>'
    o=[]
    w=o.append
    if live:
        w('trait Lives: ?Send { type Live: ?Send + ?Discard + Fungible; }')
        w('impl Lives for u32 { type Live = (); }')
        w('impl<T: ?Send + Lives> Lives for Option<T> { type Live = T::Live; }')
        w('impl<A: ?Send + Lives, B: ?Send + Lives> Lives for Pair<A, B> { type Live = (A::Live, B::Live); }')
        w('impl<z: Lifetime> Lives for View<z> { type Live = Alive<z>; }')
        w('impl<z: Lifetime> Lives for Src<z> { type Live = Alive<z>; }')
        w('impl<I: ?Send + Lives, F: ?Send + Lives, B: ?Send> Lives for Map<I, F, B> { type Live = (I::Live, F::Live); }')
        w('impl<I: ?Send + Lives, P: ?Send + Lives> Lives for Filter<I, P> { type Live = (I::Live, P::Live); }')
        w('impl<I: ?Send + Lives> Lives for Take<I> { type Live = I::Live; }')
        w('impl<z: Lifetime> Lives for AddTo<z> { type Live = Alive<z>; }')
        w('impl<z: Lifetime> Lives for Big<z> { type Live = Alive<z>; }')
    w(f'trait Dup: ?Send{sup} {{ fn dup(&self) -> Self{n(S)}; }}')
    w(f'trait Same: ?Send{sup} {{ fn same(&self, other: &Self) -> bool{n(S)}; }}')
    w(f'trait Fun<A: ?Send>: ?Send{sup} {{ type Out: ?Send + Discard{sup}; {lv("fn out(l: &<Self as Lives>::Live) -> &<Self::Out as Lives>::Live; ")}fn call(&self, a: A) -> Self::Out{n(S)}; }}')
    w(f'trait Test<A: ?Send>: ?Send{sup} {{ fn test(&self, a: &A) -> bool{n(S)}; }}')
    w(f'trait It: ?Send{sup} {{ type Item: ?Send + Discard{sup}; {lv("fn item(l: &<Self as Lives>::Live) -> &<Self::Item as Lives>::Live; ")}fn next(&mut self) -> Option<Self::Item>{n(S)}; }}')
    w(f'struct View{life} {{ r: {ref} }}\nstruct Src{life} {{ r: {ref}, left: u32 }}')
    w('struct Pair<A: ?Send, B: ?Send> { a: A, b: B }')
    w('struct Map<I: ?Send, F: ?Send, B: ?Send> { i: I, f: F, b: Phantom<B> }'.replace(', b: Phantom<B>','') if False else 'struct Map<I: ?Send, F: ?Send, B: ?Send> { i: I, f: F, last: Option<B> }')
    w('struct Filter<I: ?Send, P: ?Send> { i: I, p: P }\nstruct Take<I: ?Send> { i: I, left: u32 }')
    w(f'struct AddTo{life} {{ r: {ref} }}\nstruct Big{life} {{ r: {ref} }}')
    w('impl Dup for u32 { fn dup(&self) -> u32%s { self } }'%(' needs(&())' if live else ''))
    w('impl Same for u32 { fn same(&self, other: &u32) -> bool%s { self == other } }'%(' needs(&())' if live else ''))
    w(f'impl{life} Dup for View{at} {{ fn dup(&self) -> View{at}{n(al)} {{ View {{ r: self.r }} }} }}')
    w(f'impl{life} Same for View{at} {{ fn same(&self, other: &View{at}) -> bool{n(al)} {{ {get} == {get.replace("self","other")} }} }}')
    w(f'impl<T: ?Send + Dup> Dup for Option<T> {{ fn dup(&self) -> Option<T>{n("T::Live")} {{ match &self {{ Some(x) => Some(x.dup()), None => None }} }} }}')
    w(f'impl<T: ?Send + Same> Same for Option<T> {{ fn same(&self, other: &Option<T>) -> bool{n("T::Live")} {{ match &self {{ Some(x) => match &other {{ Some(y) => x.same(&y), None => false }}, None => match &other {{ Some(_) => false, None => true }} }} }} }}')
    w(f'impl<A: ?Send + Dup, B: ?Send + Dup> Dup for Pair<A, B> {{ fn dup(&self) -> Pair<A, B>{N("(A::Live, B::Live)")} {{ Pair {{ a: self.a.dup(){L("l.0")}, b: self.b.dup(){L("l.1")} }} }} }}')
    w(f'impl<A: ?Send + Same, B: ?Send + Same> Same for Pair<A, B> {{ fn same(&self, other: &Pair<A, B>) -> bool{N("(A::Live, B::Live)")} {{ self.a.same(&other.a){L("l.0")} && self.b.same(&other.b){L("l.1")} }} }}')
    w(f'impl{life} It for Src{at} {{ type Item = View{at}; {lv("fn item(l: &<Src<z> as Lives>::Live) -> &<View<z> as Lives>::Live { &l } ")}fn next(&mut self) -> Option<View{at}>{n(al)} {{ if self.left == 0 {{ None }} else {{ self.left = self.left.wrapping_sub(1); Some(View {{ r: self.r }}) }} }} }}')
    w(f'impl{life} Fun<View{at}> for AddTo{at} {{ type Out = u32; {lv("fn out(l: &<AddTo<z> as Lives>::Live) -> &<u32 as Lives>::Live { &UNIT } ")}fn call(&self, a: View{at}) -> u32{n(al)} {{ {get}.wrapping_add({"a.r.get()" if live else "a.r"}) }} }}')
    w(f'impl{life} Test<View{at}> for Big{at} {{ fn test(&self, a: &View{at}) -> bool{n(al)} {{ {get} <= {"a.r.get()" if live else "a.r"} }} }}')
    w(f'impl<I: ?Send + It, F: ?Send + Fun<I::Item, Out = B>, B: ?Send + Discard{sup}> It for Map<I, F, B> {{ type Item = B; {lv("fn item(l: &<Map<I, F, B> as Lives>::Live) -> &<B as Lives>::Live { &F::out(&snd(&l)) } ")}fn next(&mut self) -> Option<B>{N("(I::Live, F::Live)")} {{ match self.i.next(){L("l.0")} {{ Some(x) => Some(self.f.call(x){L("l.1")}), None => None }} }} }}')
    w(f'impl<I: ?Send + It, P: ?Send + Test<I::Item>> It for Filter<I, P> {{ type Item = I::Item; {lv("fn item(l: &<Filter<I, P> as Lives>::Live) -> &<I::Item as Lives>::Live { &I::item(&fst(&l)) } ")}fn next(&mut self) -> Option<I::Item>{N("(I::Live, P::Live)")} {{ match self.i.next(){L("l.0")} {{ Some(x) => if self.p.test(&x){L("l.1")} {{ Some(x) }} else {{ None }}, None => None }} }} }}')
    w(f'impl<I: ?Send + It> It for Take<I> {{ type Item = I::Item; {lv("fn item(l: &<Take<I> as Lives>::Live) -> &<I::Item as Lives>::Live { &I::item(&l) } ")}fn next(&mut self) -> Option<I::Item>{n("I::Live")} {{ if self.left == 0 {{ None }} else {{ self.left = self.left.wrapping_sub(1); self.i.next() }} }} }}')
    w(f'fn twice<T: ?Send + Dup + Discard>(x: &T) -> Pair<T, T>{n("T::Live")} {{ Pair {{ a: x.dup(), b: x.dup() }} }}')
    w(f'fn alike<T: ?Send + Dup + Same + Discard>(x: &T) -> bool{n("T::Live")} {{ let y = x.dup(); x.same(&y) }}')
    w(f'fn sum<I: ?Send + It<Item = u32> + Discard>(i: I) -> u32{n("I::Live")} {{ let mut i = i; let mut s = 0u32; loop {{ match i.next() {{ Some(x) => {{ s = s.wrapping_add(x); }} None => {{ break; }} }} }} s }}')
    w(f'fn chain<J: ?Send + It + Discard, F: ?Send + Fun<J::Item, Out = u32> + Discard>(j: J, f: F) -> u32{N("(J::Live, F::Live)") if False else (" needs(&J::Live, &F::Live)" if live else "")} {{ let m: Map<J, F, u32> = Map {{ i: j, f, last: None }}; sum(m) }}')
    # an item is used with the iterator's permission alone
    w(f'fn all_alike<I: ?Send + It + Discard>(i: I) -> bool{N("I::Live")} where I::Item: Same {{ let mut i = i; loop {{ match i.next() {{ Some(x) => {{ let ok = x.same(&x){L("I::item(&l)")}; if !ok {{ return false; }} }} None => {{ return true; }} }} }} }}')
    return '\n'.join(o)
HEAD_L='static UNIT: () = ();\nfn fst<X: ?Send + ?Discard, Y: ?Send + ?Discard>(l: &(X, Y)) -> &X { &l.0 }\nfn snd<X: ?Send + ?Discard, Y: ?Send + ?Discard>(l: &(X, Y)) -> &Y { &l.1 }\nuse std::lifetime::{Lifetime, Ref, Alive};\nuse foundation::perm::Fungible;\n'
MAIN_L='''fn main() -> u32 { let n = 20u32; using<k> n.lend() as r {
  let v = View { r }; let ok = alike(&v) && all_alike(Src { r, left: 2 });
  let m: Map<Src<k>, AddTo<k>, u32> = Map { i: Src { r, left: 1 }, f: AddTo { r }, last: None };
  let s = sum(m); if ok { s.wrapping_add(2) } else { 0 } } }'''
MAIN_P='''fn main() -> u32 { let r = 20u32; 
  let v = View { r }; let ok = alike(&v) && all_alike(Src { r, left: 2 });
  let m: Map<Src, AddTo, u32> = Map { i: Src { r, left: 1 }, f: AddTo { r }, last: None };
  let s = sum(m); if ok { s.wrapping_add(2) } else { 0 } }'''
if __name__=='__main__':
    open('s_live.prvb','w').write(HEAD_L+slice_(True)+'\n'+MAIN_L+'\n')
    open('s_plain.prvb','w').write(slice_(False)+'\n'+MAIN_P+'\n')
