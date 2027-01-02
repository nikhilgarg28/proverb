import os
base='''use std::sync::{Acquire, Atomic};
use std::logical::ModelOf;
pub trait Condition<T: ?Discard> {
    open logic fn answer(c: %s, v: %s) -> Prop;
    fn holds(&self, v: &T) -> (r: bool) gives(@(r === true <==> Self::answer(%s, %s)));
}
#[derive(!Discard)]
pub struct Queue { len: u32, full: bool, n: Atomic<u32> }
struct C { limit: u32 }
impl Condition<Queue> for C {
    open logic fn answer(c: %s, v: %s) -> Prop { %s }
    fn holds(&self, v: &Queue) -> (r: bool) gives(@(r === true <==> Self::answer(%s, %s))) { %s }
}
'''
def w(n,snap,logic,body):
    t=(lambda x:f'Snap<{x}>') if snap else (lambda x:f'ModelOf<{x}>')
    a=('snap!(self)','snap!(v)') if snap else ('self','v')
    os.makedirs(n,exist_ok=True)
    open(f'{n}/{n}.prvb','w').write(base%(t('Self'),t('T'),*a,t('Self'),t('Queue'),logic,*a,body))
w('m_lt',0,'v.len < c.limit','v.len < self.limit')
w('m_and',0,'v.len < c.limit && v.full === false','v.len < self.limit && !v.full')
w('m_add',0,'v.len + 1 < c.limit','(v.len as u64) + 1 < (self.limit as u64)')
w('m_load',0,'v.full === true','v.n.load(Acquire {}) == 0')
w('s_modelof',1,'u32::model_of(v.len) < u32::model_of(c.limit)','v.len < self.limit')
