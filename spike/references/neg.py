import gen,re
base=gen.HEAD_L+gen.slice_(True)+'\n'
def w(n,extra,main='fn main() -> u32 { 0 }'): open(n+'.prvb','w').write(base+extra+'\n'+main+'\n')
w('n1_unlisted','fn f<T: ?Send + Dup + Discard>(x: &T) -> T { x.dup() }')
w('n2_item_without_step','fn f<I: ?Send + It + Discard>(i: I) -> bool needs(&I::Live) where I::Item: Same { let mut i = i; match i.next() { Some(x) => x.same(&x), None => true } }')
w('n3_other_lifetime','fn f<j: Lifetime, k: Lifetime>(v: &View<j>) -> bool needs(&Alive<k>) { alike(&v) }')
w('n3_right_lifetime','fn f<j: Lifetime, k: Lifetime>(v: &View<j>) -> bool needs(&Alive<j>) { alike(&v) }')
w('n4_one_of_two','fn f<A: ?Send + Dup + Discard, B: ?Send + Dup + Discard>(p: &Pair<A, B>) -> Pair<A, B> needs(&A::Live) { p.dup() }')
w('n5_after_end','','fn main() -> u32 { let n = 20u32; let mut keep = None; using<k> n.lend() as r { keep = Some(View { r }); } if keep.same(&keep) { 1 } else { 0 } }')
w('n6_iterator_after_end','','fn main() -> u32 { let n = 20u32; let mut keep = None; using<k> n.lend() as r { let m: Map<Src<k>, AddTo<k>, u32> = Map { i: Src { r, left: 1 }, f: AddTo { r }, last: None }; keep = Some(m); } 0 }')
w('n7_filter_wrong_step','struct Fi<I: ?Send, P: ?Send> { i: I, p: P }\nimpl<I: ?Send + Lives, P: ?Send + Lives> Lives for Fi<I, P> { type Live = (I::Live, P::Live); }\nimpl<I: ?Send + It, P: ?Send + It> It for Fi<I, P> { type Item = I::Item; fn item(l: &<Fi<I, P> as Lives>::Live) -> &<I::Item as Lives>::Live { &P::item(&snd(&l)) } fn next(&mut self) -> Option<I::Item> needs(l: &(I::Live, P::Live)) { self.i.next() # (&l.0) } }')
