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

/-- Select a proposition from the payload constructor. The empty alternative
is eliminated by its stored proof of False. -/
def selectProposition (variants : List (List Term)) (handlers : List Term)
    (payload : Term) : Except String Term := do
  match variants,handlers with
  | [],[] =>
    let impossible := apps (.constant "PSigma.fst" [0,1])
      [c "False",.lam (c "False") unit,payload]
    return apps (.constant "False.elim" [1]) [.sort 0,impossible]
  | fields::rest,firstHandler::otherHandlers =>
    let first := RuntimeModel.productType fields unit
    let tail := payloadType rest
    let choices := family first tail
    let output : Term := .lam (c "Bool")
      (.pi (.app (RuntimeModel.shift 1 choices) (.bound 0)) (.sort 0))
    let liftedFields := fields.map (RuntimeModel.shift 1)
    let arguments ← (List.range fields.length).mapM
      (RuntimeModel.project liftedFields unit (.bound 0))
    let firstBranch : Term := .lam first (apps (RuntimeModel.shift 1 firstHandler) arguments)
    let liftedRest := rest.map (List.map (RuntimeModel.shift 1))
    let liftedHandlers := otherHandlers.map (RuntimeModel.shift 1)
    let tag := apps (.constant "PSigma.fst" [1,1]) [c "Bool",choices,payload]
    let data := apps (.constant "PSigma.snd" [1,1]) [c "Bool",choices,payload]
    let fallback ← selectProposition liftedRest liftedHandlers (.bound 0)
    return apps (.constant "Bool.rec" [1]) [output,firstBranch,.lam tail fallback,tag,data]
  | _,_ => throw "enum model: one range handler per variant is required"
termination_by variants.length
decreasing_by simp

end Proverb.EnumModel
