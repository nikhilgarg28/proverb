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
gen mat "" 'Option<u32>' 'match v { Some(_) => true, _ => false }' 'if matches!(v, Some(_)) { true } else { false }'
gen matq "" 'Option<u32>' 'matches!(v, Some(_))' 'if matches!(v, Some(_)) { true } else { false }'
gen mat3 "" 'Option<u32>' 'match v { Some(n) => n > 2, _ => false }' 'match v { Some(n) if n > 2 => true, _ => false }'
gen mat4 "" 'Option<u32>' 'match v { Some(n) => n > 2, _ => false }' 'if matches!(v, Some(n) if n > 2) { true } else { false }'
gen matq3 "" 'Option<u32>' 'matches!(v, Some(n) if n > 2)' 'if matches!(v, Some(n) if n > 2) { true } else { false }'
gen matq4 "" 'Q' 'matches!(v.len, 2 | 3)' 'if matches!(v.len, 2 | 3) { true } else { false }'
gen bb "pub b: bool" Q '(v.stop === true <==> c.b === true)' 'if v.stop == self.b { true } else { false }'
gen bb2 "pub b: bool" Q 'v.stop === c.b' 'v.stop == self.b'
gen bb3 "pub b: bool" Q 'v.stop == c.b' 'v.stop == self.b'
gen bbn "pub b: bool" Q 'v.stop != c.b' 'v.stop != self.b'
gen ifval "" Q '(if _h: decide!(v.len > 3) { v.room } else { 7 }) > 5' 'let t = if v.len > 3 { v.room } else { 7 }; t > 5'
gen ifval2 "" Q 'if _h: decide!(v.len > 3) { v.room > 5 } else { 7 > 5 }' '(if v.len > 3 { v.room } else { 7 }) > 5'
gen ifval3 "" Q 'if _h: decide!(v.len > 3) { v.room > 5 } else { 7 > 5 }' 'if v.len > 3 { v.room > 5 } else { 7 > 5 }'
gen arith "pub extra: u32" Q 'v.len + c.extra < v.room' 'let extra = self.extra; (v.len as u64) + (extra as u64) < (v.room as u64)'
gen s "" Q 'v.signed < (v.len as Int)' '(v.signed as i64) < (v.len as i64)'
gen nar "" Q 'v.len % 256 == 3' '(v.len as u8) == 3'
gen and3 "" Q 'matches!(v.len, 2) && v.stop === true' 'if matches!(v.len, 2) && v.stop { true } else { false }'
gen andif "" Q 'v.len > 2 && v.stop === true || v.room == 1' 'if v.len > 2 && v.stop || v.room == 1 { true } else { false }'
