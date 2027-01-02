gen(){
{ cat /tmp/w10/cf/hand/head; cat <<X
struct C { $2 }
impl Condition<$3> for C {
    open logic fn answer(c: ModelOf<Self>, v: ModelOf<$3>) -> Prop { $4 }
    fn holds(&self, v: &$3) -> (r: bool) gives(@(r === true <==> Self::answer(self, v))) { $5 }
}
fn main() -> u32 { 42 }
X
} > hand/$1.prvb
}
gen cap "pub limit: u32" u32 'v < c.limit' 'let limit = self.limit; v < limit'
gen arith "pub extra: u32" Q '(v.len as u64) + (c.extra as u64) < (v.room as u64)' 'let extra = self.extra; (v.len as u64) + (extra as u64) < (v.room as u64)'
gen neg "" Q 'v.signed > -3' 'v.signed > -3'
gen mat "" 'Option<u32>' 'match v { Some(_) => true, _ => false }' 'matches!(v, Some(_))'
gen matm "" 'Option<u32>' 'match v { Some(_) => true, _ => false }' 'match v { Some(_) => true, _ => false }'
gen mat3 "" 'Option<u32>' 'match v { Some(n) => n > 2, _ => false }' 'matches!(v, Some(n) if n > 2)'
gen iff "" Q '(v.stop === true <==> (v.len > 3))' 'v.stop == (v.len > 3)'
gen nif "" Q '!(v.stop === true <==> (v.len > 3))' 'v.stop != (v.len > 3)'
gen bb "pub b: bool" Q '(v.stop === true <==> c.b === true)' 'v.stop == self.b'
gen iflet "" 'Option<u32>' 'match v { Some(n) => n > 2, _ => false }' 'if let Some(n) = v { n > 2 } else { false }'
gen ifval "" Q '(if _h: decide!(v.len > 3) { v.room } else { 7 }) > 5' '(if v.len > 3 { v.room } else { 7 }) > 5'
gen matval "" 'Option<u32>' '(match v { Some(n) => n, None => 0 }) > 5' '(match v { Some(n) => n, None => 0 }) > 5'
gen elif "" Q '(if _h: decide!(v.len > 3) { v.stop === true } else { (if _h: decide!(v.room > 3) { v.len > 1 } else { false }) })' 'if v.len > 3 { v.stop } else if v.room > 3 { v.len > 1 } else { false }'
gen range2 "" Q 'v.len < 100 && v.len + 1 < v.room' 'v.len < 100 && v.len + 1 < v.room'
gen sub "" Q 'v.len > 3 && v.len - 3 < v.room' 'v.len > 3 && v.len - 3 < v.room'
gen nested "" 'Option<Q>' 'match v { Some(q) => q.len > 2, None => false }' 'match v { Some(q) => q.len > 2, None => false }'
gen tup "" '(u32, bool)' 'v.0 > 2 && v.1 === true' 'v.0 > 2 && v.1'
gen opts "" 'Option<u32>' 'v.is_some()' 'v.is_some()'
gen boxx "" 'std::boxed::Box<u32, std::alloc::Malloc>' 'v > 3' 'v.* > 3'
gen boxy "" 'std::boxed::Box<u32, std::alloc::Malloc>' 'v.* > 3' 'v.* > 3'
