import Proverb.RuntimeModel

/-! Candidate elimination for finite enum payload models, made entirely from
the existing dependent pair projections, Bool recursor and False elimination.
The motive is dependent on the actual payload; no exhaustiveness axiom is used.
Every assembled term remains subject to the independent kernel check. -/
namespace Proverb.LogicalEnumElimination
abbrev Term := ProofKernel.Term
private def c (name : String) : Term := .constant name []
private def cu (name : String) (levels : List ProofKernel.Univ) : Term := .constant name levels
private def apps (f : Term) (xs : List Term) : Term := xs.foldl .app f
private def shift := RuntimeModel.shift
private def unit : Term := cu "PUnit" [1]

def eliminate (level : Nat) : List (List Term) → Term → List Term → Term → Except String Term
  | [],motive,[],payload =>
    pure (apps (cu "False.elim" [level]) [.app motive payload,
      apps (cu "PSigma.fst" [0,1]) [c "False",.lam (c "False") unit,payload]])
  | fields::rest,motive,handler::handlers,payload => do
    let first := RuntimeModel.productType fields unit
    let tail := EnumModel.payloadType rest
    let family := EnumModel.family first tail
    let pair (tag data : Term) (depth : Nat) :=
      apps (cu "PSigma.mk" [1,1]) [c "Bool",shift depth family,tag,data]
    let boolMotive := .lam (c "Bool")
      (.pi (.app (shift 1 family) (.bound 0))
        (.app (shift 2 motive) (pair (.bound 1) (.bound 0) 2)))
    let values ← (List.range fields.length).mapM fun i =>
      RuntimeModel.project (fields.map (shift 1)) unit (.bound 0) i
    let firstBranch := .lam first (apps (shift 1 handler) values)
    let tailMotive := .lam tail (.app (shift 1 motive) (pair (c "Bool.true") (.bound 0) 1))
    let tailBody ← eliminate level (rest.map (·.map (shift 1)))
      (shift 1 tailMotive) (handlers.map (shift 1)) (.bound 0)
    let tailBranch := .lam tail tailBody
    let tag := apps (cu "PSigma.fst" [1,1]) [c "Bool",family,payload]
    let data := apps (cu "PSigma.snd" [1,1]) [c "Bool",family,payload]
    return apps (cu "Bool.rec" [level]) [boolMotive,firstBranch,tailBranch,tag,data]
  | _,_,_,_ => throw "logical match: exactly one handler per variant is required"
termination_by variants _ _ _ => variants.length
decreasing_by simp_wf

end Proverb.LogicalEnumElimination
