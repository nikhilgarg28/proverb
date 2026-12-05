import Proverb.Litmus

namespace Proverb.TypedRequirementLitmus

private abbrev T := ProofKernel.Term
private def c (s : String) : T := .constant s []
def n : T := c "Nat"
private def seven : T := .nat "7"
private def eq7 (x : T) : T := [n,x,seven].foldl ProofKernel.Term.app (.constant "Eq" [1])
def pre : T := .lam n (eq7 (.bound 0))
def reader : FnDecl := {
  name := "read", params := [{name := "x",mode := .val,ty := .int 32}], ret := .int 32,
  body := some (.ret (.copy (.loc "x")) []),
  typedPostcondition := some {
    condition := .lam n (.lam n (eq7 (.bound 0)))
    proof := .lam n (.lam (eq7 (.bound 0)) (.bound 0))} }
def caller (argument : Nat) : FnDecl :=
  let remaining := ProofKernel.Term.pi n (.pi (eq7 (.bound 0)) (eq7 (.bound 1)))
  let first := [n,seven].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let rest := ProofKernel.Term.lam n (.lam (eq7 (.bound 0)) (.bound 0))
  {name := "main", ret := .int 32,
   body := some (.seq (.var "r" (.int 32)) (.seq
     (.assign (.loc "r") (.call "read" [.val (.nat argument)] [] []))
     (.ret (.copy (.loc "r")) []))),
   typedPostcondition := some {
     condition := pre
     proof := [eq7 seven,remaining,first,rest].foldl ProofKernel.Term.app (c "And.intro")}}

private def genericCall (other : Nat) : Program := Id.run do
  let b := ProofKernel.Term.bound
  let eq (ty a v : T) : T := [ty,a,v].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let telescope (term : T) := ProofKernel.Term.lam (.sort 1) (.lam (b 0) (.lam (b 1) term))
  let same := eq (b 2) (b 1) (b 0)
  let take : GenericFnDecl := {parameters := [{name := "A",copy := true}],definition := {
    name := "take",params := [{name := "a",mode := .val,ty := .param "A"},
                              {name := "b",mode := .val,ty := .param "A"}],
    ret := .param "A",body := some (.seq (.drop (.loc "b")) (.ret (.move (.loc "a")) [])),
    typedPostcondition := some {
      models := [.param "A"],requirement := some (telescope same)
      condition := telescope (.lam (b 2) (eq (b 3) (b 0) (b 1)))
      proof := telescope (.lam same (b 0))}}}
  let call := RVal.instance (.function "take" [.int 32] []) [.val (.nat 7),.val (.nat other)] [] []
  let main := {caller 7 with body := some (.seq (.var "r" (.int 32)) (.seq
    (.assign (.loc "r") call) (.ret (.copy (.loc "r")) [])))}
  return {fns := [main],genericFns := [take]}

def tests : List Litmus.Test := Id.run do
  let checked := {reader with typedPostcondition := reader.typedPostcondition.map fun p => {p with requirement := some pre}}
  let altered := {checked with body := some (.seq (.assign (.loc "x") (.use (.nat 8))) (.ret (.copy (.loc "x")) []))}
  let malformed := {checked with typedPostcondition := checked.typedPostcondition.map fun p => {p with requirement := some n}}
  let untyped := {caller 8 with typedPostcondition := none}
  let independent : FnDecl := {name := "unrelated",ret := .int 32,body := some (.ret (.nat 19) [])}
  return [
    {name := "generic requirement uses the instantiated parameter model",rule := "core.check.instance",accept := true,
     prog := genericCall 7,run := some (.returned "7")},
    {name := "generic requirement must hold before receiving the result",rule := "core.check.instance",accept := false,
     prog := genericCall 8},
    {name := "unrelated function needs no typed requirement certificate",rule := "core.check.call",accept := true,
     prog := {fns := [checked,independent,caller 7]},run := some (.returned "7")},
    {name := "typed requirement discharged at a direct call",rule := "core.check.call",accept := true,
     prog := {fns := [checked,caller 7]},run := some (.returned "7")},
    {name := "typed requirement checked at the actual argument",rule := "core.check.call",accept := false,
     prog := {fns := [checked,caller 8]}},
    {name := "typed entry requirement names the old value",rule := "core.check.call",accept := false,
     prog := {fns := [altered,caller 7]}},
    {name := "typed requirement of unused declaration must be a predicate",rule := "core.check.call",accept := false,
     prog := {fns := [malformed]}},
    {name := "typed requirement cannot be skipped by an unchecked caller",rule := "core.check.call",accept := false,
     prog := {fns := [checked,untyped]}}]

end Proverb.TypedRequirementLitmus
