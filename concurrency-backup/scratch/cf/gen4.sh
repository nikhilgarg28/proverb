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
gen s1 "" Q 'v.signed < v.len' '(v.signed as i64) < (v.len as i64)'
gen s2 "" Q 'v.len < v.signed' '(v.len as i64) < (v.signed as i64)'
gen s3 "" Q 'v.signed + v.len > 3' '(v.signed as i64) + (v.len as i64) > 3'
gen s4 "" Q 'v.signed < foundation::logical::Widen::widen(v.len)' '(v.signed as i64) < (v.len as i64)'
