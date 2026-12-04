import Proverb.TypedPostconditionLitmus

/-! Signed runtime values have mathematical Int models. The runtime width still
checks separately; these certificates cannot turn an out-of-range value into a
valid operand, change its sign, or identify signed and unsigned models. -/
namespace Proverb.SignedModelLitmus
open Litmus
private def c (n : String) : ProofKernel.Term := .constant n []
private def integer : Int → ProofKernel.Term
  | .ofNat n => .app (c "Int.ofNat") (.nat (toString n))
  | .negSucc n => .app (c "Int.negSucc") (.nat (toString n))
private def equal (a b : ProofKernel.Term) : ProofKernel.Term :=
  [c "Int",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def refl (a : ProofKernel.Term) : ProofKernel.Term :=
  [c "Int",a].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])

def identity (ty : Ty) : FnDecl := {
  name := "identity",params := [{name := "n",mode := .val,ty}],ret := ty
  typedPostcondition := some {
    condition := .lam (c "Int") (.lam (c "Int") (equal (.bound 0) (.bound 1)))
    proof := .lam (c "Int") (refl (.bound 0))}
  body := some (.ret (mv "n") [])}

private def constant (width : Nat) (n promised : Int) (target := false) : Program :=
  let ty := if target then Ty.targetInt width true else Ty.sint width
  let operand := if target then Operand.targetInteger width true n else Operand.integer width true n
  {fns := [{
    name := "main",ret := ty,body := some (.ret operand []),
    typedPostcondition := some {
      condition := .lam (c "Int") (equal (.bound 0) (integer promised))
      proof := refl (integer promised)}}]}

def tests : List Test := ([8,16,32,64,128].flatMap fun width =>
  let lo : Int := -(Int.ofNat (2^(width-1)))
  let hi : Int := Int.ofNat (2^(width-1)-1)
  [{name := s!"signed {width} input retains its exact Int model",rule := "types.logical.model",accept := true,
    prog := {fns := [identity (.sint width),{
      name := "main",ret := .sint width,body := some (blk [
        letv "result" (.sint width) (.call "identity" [.val (.integer width true (-42))] [] []),
        .ret (mv "result") []])}]},run := some (.returned "-42")},
   {name := s!"signed {width} input cannot use a Nat certificate",rule := "types.logical.model",accept := false,
    prog := {fns := [{identity (.sint width) with typedPostcondition := TypedPostconditionLitmus.identity.typedPostcondition}]}},
   {name := s!"signed {width} out of range cannot be certified",rule := "types.literal.range",accept := false,
    prog := constant width (hi+1) (hi+1)}] ++
  ([lo,-1,0,hi].flatMap fun n => [
    {name := s!"signed {width} model retains literal {n}",rule := "types.logical.model",accept := true,
      prog := constant width n n,run := some (.returned (toString n))},
    {name := s!"signed {width} literal {n} cannot prove its successor",rule := "logic.theory",accept := false,
      prog := constant width n (n+1)}])) ++
  ([32,64].flatMap fun width => [
    {name := s!"target signed {width} retains a negative model",rule := "types.logical.model",accept := true,
      prog := constant width (-7) (-7) true,run := some (.returned "-7")},
    {name := s!"target signed {width} cannot change a negative model",rule := "logic.theory",accept := false,
      prog := constant width (-7) 7 true}])

/-- Generated value substitutions include large magnitudes, opposite signs,
invalid widths' bounds, wrong models and forged witnesses. -/
def generated (seed : Nat) : Program × Bool := Id.run do
  let width := [8,16,32,64,128][seed % 5]!
  let limit := 2^(width-1)
  let n := -(Int.ofNat ((seed*7919+17) % limit + 1))
  let choice := seed / 5 % 6
  let p := constant width n (if choice == 1 then n+1 else if choice == 2 then -n else n)
  if choice == 3 then return (constant width (Int.ofNat limit) (Int.ofNat limit),false)
  if choice == 4 then return ({fns := [{identity (.sint width) with
    typedPostcondition := TypedPostconditionLitmus.identity.typedPostcondition}]},false)
  if choice == 5 then return ({p with fns := p.fns.map fun f => {f with
    typedPostcondition := f.typedPostcondition.map fun post => {post with proof := c "True.intro"}}},false)
  return (p,choice == 0)

def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,expected) := generated seed
    (checkProgram p (some env)).isOk == expected

end Proverb.SignedModelLitmus
