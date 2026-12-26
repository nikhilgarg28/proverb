# the trial's foundation/int/mod.prvb: every integer operator, declared
U=["u8","u16","u32","u64","u128","usize"]; S=["i8","i16","i32","i64","i128","isize"]
out=["""// Trial: the integer operators, declared.
use foundation::logical::{pow2, pred, Nat};

#[attr(Lang { item: "nat.div_le" })]
pub logic fn div_le(a: Nat, b: Nat) -> @(a / b <= a) { .. }

#[attr(Lang { item: "nat.mod_lt" })]
pub logic fn mod_lt(a: Nat, b: Nat, h: @(1 <= b)) -> @(a % b < b) { .. }

#[attr(Lang { item: "nat.land_le_left" })]
pub logic fn land_le_left(a: Nat, b: Nat) -> @(a & b <= a) { .. }

#[attr(Lang { item: "nat.land_le_right" })]
pub logic fn land_le_right(a: Nat, b: Nat) -> @(a & b <= b) { .. }

// The core's own power of two, which shifts are stated with.
#[attr(Lang { item: "pow2" })]
logic fn core_pow2(n: Nat) -> Nat { .. }
"""]
def d(item,name,ps,ret,needs,gives,body=None):
    t=f'#[attr(Lang {{ item: "intrinsic.{item}" }})]\npub fn {name}({ps}) -> (r: {ret})'
    if needs: t+=f"\n    needs(@({needs}))"
    t+="\n    gives("+", ".join(f"@({g})" for g in gives)+")"
    t+=(";\n" if body is None else "\n{\n"+"".join(f"    {l}\n" for l in body)+"}\n")
    out.append(t)
def bits(t): return t[1:] if t[1:]!="size" else ("usize::BITS" )
for T in U+S:
    u=T in U; W=bits(T); H=f"{int(W)-1}" if W.isdigit() else "usize::BITS - 1"
    fit=lambda e: f"{e} < pow2({W})" if u else f"0 - pow2({H}) <= {e} && {e} < pow2({H})"
    two=f"a: {T}, b: {T}"
    d(f"add.proved.{T}",f"add_{T}",two,T,fit("a + b"),["r === a + b"])
    d(f"sub.proved.{T}",f"sub_{T}",two,T,"b <= a" if u else fit("a - b"),["r === a - b"])
    d(f"mul.proved.{T}",f"mul_{T}",two,T,fit("a * b"),["r === a * b"])
    nz="b != 0" if u else f"b !== 0 && !(a === 0 - pow2({H}) && b === 0 - 1)"
    if u:
        d(f"div.proved.{T}",f"div_{T}",two,T,nz,["r === a / b","r <= a"],["let r = a / b;","r # (_, div_le(a, b))"])
        d(f"rem.proved.{T}",f"rem_{T}",two,T,nz,["r === a % b","r < b"],["let r = a % b;","r # (_, mod_lt(a, b, _))"])
        d(f"and.wrapping.{T}",f"and_{T}",two,T,None,["r === a & b","r <= a && r <= b"],["let r = a & b;","let le_a = land_le_left(a, b);","let le_b = land_le_right(a, b);","r # (_, _)"])
    else:
        d(f"div.proved.{T}",f"div_{T}",two,T,nz,["r === a / b"])
        d(f"rem.proved.{T}",f"rem_{T}",two,T,nz,["r === a % b"])
        d(f"and.wrapping.{T}",f"and_{T}",two,T,None,["r === a & b"])
        d(f"neg.proved.{T}",f"neg_{T}",f"a: {T}",T,f"a !== 0 - pow2({H})",["r === -a"])
    d(f"or.wrapping.{T}",f"or_{T}",two,T,None,["r === a | b"])
    d(f"xor.wrapping.{T}",f"xor_{T}",two,T,None,["r === a ^ b"])
    d(f"not.{T}",f"not_{T}",f"a: {T}",T,None,[f"r === a ^ {str(2**int(W)-1) if W.isdigit() else "pred(pow2(usize::BITS))"}" if u else "r === !a"])
    for o,s in (("eq","=="),("ne","!="),("lt","<"),("le","<="),("gt",">"),("ge",">=")):
        d(f"{o}.{T}",f"{o}_{T}",two,"bool",None,[f"r <==> a {s} b"])
    for A in U:
        d(f"shl.proved.{T}",f"shl_{T}_{A}",f"a: {T}, b: {A}",T,fit("a << b"),["r === a << b"])
        d(f"shr.wrapping.{T}",f"shr_{T}_{A}",f"a: {T}, b: {A}",T,None,["r === a >> b","r <= a"] if u else ["r === a >> b"],["let r = a >> b;","r # (_, div_le(a, core_pow2(b)))"] if u else None)
open("foundation/int/mod.prvb","w").write("\n".join(out))
