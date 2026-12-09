import Proverb.ModelTerms

/-! A finite tagged payload model using only the admitted Boolean and dependent
product primitives. No recursive payload or new kernel constant is assumed. -/
namespace Proverb.EnumModel
abbrev Term := ProofKernel.Term
private def c (name : String) : Term := .constant name []
private def apps (f : Term) (arguments : List Term) : Term := arguments.foldl .app f
private def unit : Term := .constant "PUnit" [1]
private def unitValue : Term := .constant "PUnit.unit" [1]

/-- The empty payload alternative has no inhabitants, but lives in Type. -/
def empty : Term := apps (.constant "PSigma" [0,1]) [c "False",.lam (c "False") unit]

def family (first rest : Term) : Term := .lam (c "Bool")
  (apps (.constant "Bool.rec" [2]) [
    .lam (c "Bool") (.sort 1),RuntimeModel.shift 1 first,RuntimeModel.shift 1 rest,.bound 0])

def choice (first rest : Term) : Term :=
  apps (.constant "PSigma" [1,1]) [c "Bool",family first rest]

def payloadType : List (List Term) → Term
  | [] => empty
  | fields::rest => choice (RuntimeModel.productType fields unit) (payloadType rest)

def payloadValue : List (List Term) → Nat → List Term → Except String Term
  | [],_,_ => throw "enum model: unknown variant"
  | fields::rest,0,values => do
    let first := RuntimeModel.productType fields unit
    return apps (.constant "PSigma.mk" [1,1]) [c "Bool",family first (payloadType rest),
      c "Bool.false",← RuntimeModel.productValue fields unit values unitValue]
  | fields::rest,index+1,values => do
    let first := RuntimeModel.productType fields unit
    return apps (.constant "PSigma.mk" [1,1]) [c "Bool",family first (payloadType rest),
      c "Bool.true",← payloadValue rest index values]

/-- The arm applied to the payload `p`'s components, `p` of the product of
`fields`. -/
def applyFields (fields : List Term) (arm p : Term) : Except String Term := do
  let mut out := arm
  for i in List.range fields.length do
    out := .app out (← RuntimeModel.project fields unit p i)
  return out

/-- Case analysis of the enum payload `v` into the type `R` (of `Type`):
each arm, in variant order, is a function of its variant's components to
`R`. The tag is eliminated with `Bool.rec` at the motive `b ↦ family b → R`
and applied to the payload, so the kernel reduces it on a value built by
`payloadValue`. -/
def cases : List (List Term) → Term → List Term → Term → Except String Term
  | [], R, [], v =>
    pure (apps (.constant "False.elim" [1]) [R, apps (.constant "PSigma.fst" [0,1]) [c "False",.lam (c "False") unit,v]])
  | fields::rest, R, arm::arms, v => do
    let first := RuntimeModel.productType fields unit
    let fam := family first (payloadType rest)
    let fst := apps (.constant "PSigma.fst" [1,1]) [c "Bool",fam,v]
    let snd := apps (.constant "PSigma.snd" [1,1]) [c "Bool",fam,v]
    let motive := .lam (c "Bool") (.pi (.app (RuntimeModel.shift 1 fam) (.bound 0)) (RuntimeModel.shift 2 R))
    -- Under each arm's binder the payload types, which may name outer
    -- binders, are shifted with everything else.
    let under := List.map (RuntimeModel.shift 1)
    let onFirst := .lam first (← applyFields (under fields) (RuntimeModel.shift 1 arm) (.bound 0))
    let onRest := .lam (payloadType rest)
      (← cases (rest.map under) (RuntimeModel.shift 1 R) (arms.map (RuntimeModel.shift 1)) (.bound 0))
    return apps (.constant "Bool.rec" [1]) [motive,onFirst,onRest,fst,snd]
  | _, _, _, _ => throw "enum cases: the arms and the variants differ in number"
termination_by vs => vs.length
decreasing_by simp [List.length_map]

end Proverb.EnumModel
