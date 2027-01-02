base='''use std::lifetime::{Lifetime, Ref};
use std::logical::ModelOf;
trait Counted { logic fn counted(s: ModelOf<Self>, n: ModelOf<u32>) -> Prop; fn count(&self) -> (r: u32) gives(@(Self::counted(self, r))); }
struct Near%s { %s count: u32 }
impl%s Counted for Near%s {
    logic fn counted(s: ModelOf<Self>, n: ModelOf<u32>) -> Prop { n === s.count }
    fn count(&self) -> (r: u32) gives(@(Self::counted(self, r))) { let r = self.count; %s }
}
fn main() -> u32 { 42 }
'''
H="let h: @(unfold!(Self::counted(self, r))) = _; r # (%s)"
forms={'plain':('','',''),'gen':('<T: ?Discard>','v: T,','<T>'),'ref':('<o: Lifetime, T: ?Discard>','v: Ref<o, T>,','<o, T>'),'refu':('<o: Lifetime>','v: Ref<o, u32>,','<o>')}
ends={'h':H%'h','hole':H%'_','none':'r # (_)'}
for a,(g,f,u) in forms.items():
  for b,e in ends.items(): open(f'c_{a}_{b}.prvb','w').write(base%(g,f,g,u,e))
