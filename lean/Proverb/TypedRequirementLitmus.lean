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

private def mutableCall (written expected : Nat) (overwrite : Bool := false) : Program := Id.run do
  let natural (v : Nat) : T := .nat (toString v)
  let equal (x y : T) : T := [n,x,y].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let eq42 := fun (x : T) => equal x (natural 42)
  let refl42 := [n,natural 42].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let setter : FnDecl := {
    name := "set",params := [{name := "x",mode := .mut,ty := .int 32}],ret := .int 32,
    body := some (blk [.drop (.loc "x"), .assign (.loc "x") (.use (.nat written)),.ret (.nat 7) []]),
    typedPostcondition := some {
      condition := .lam n (.lam n (.lam n (eq42 (.bound 1))))
      proof := .lam n refl42}}
  let dst := if overwrite then "x" else "r"
  let main : FnDecl := {
    name := "main",ret := .int 32,
    body := some (blk [Litmus.letv "x" (.int 32) (.use (.nat 7)), .var "r" (.int 32),
      .assign (.loc dst) (.call "set" [.mut (.loc "x")] [] []), .ret (.copy (.loc "x")) []]),
    typedPostcondition := some {
      condition := .lam n (equal (.bound 0) (natural expected))
      proof := .lam n (.lam n (.lam (eq42 (.bound 1)) (.bound 0)))}}
  return {fns := [setter,main]}

private def borrowedRequirement (argument key : Nat) (lend : Bool) : Program := Id.run do
  let need (k : Nat) : Param := ⟨"ticket", .shr, .perm "Ticket" (.nat k)⟩
  let contract := reader.typedPostcondition.map fun post => {post with requirement := some pre}
  let checked := {reader with needs := [need 0], typedPostcondition := contract}
  let loan := if lend then [LArg.shr "ticket"] else []
  let client := {caller argument with name := "client", needs := [need key], body := some (blk [
    .var "r" (.int 32), .assign (.loc "r") (.call "read" [.val (.nat argument)] loan []),
    .ret (.copy (.loc "r")) []])}
  let main : FnDecl := {name := "main",ret := .int 32,body := some (.ret (.nat 0) [])}
  return {perms := [("Ticket",false)],fns := [checked,client,main]}

private def memberCall (argument : Nat) (implRequirement : Option T := some pre)
    (certified : Bool := true) : Program := Id.run do
  let contract := reader.typedPostcondition.map fun p => {p with requirement := some pre}
  let declared : GenericFnDecl := {definition := {reader with body := none,typedPostcondition := contract}}
  let app : TraitApplication := {name := "Read",receiver := .int 32}
  -- An implementation omitting the requirement has its own valid body proof.
  -- Only comparison with the public trait signature should reject it.
  let implPost := reader.typedPostcondition.map fun p => {p with
    requirement := implRequirement
    proof := if implRequirement.isSome then p.proof else .lam n
      ([n,seven].foldl ProofKernel.Term.app (.constant "Eq.refl" [1]))}
  let implBody := if implRequirement.isSome then reader.body else some (.ret (.nat 7) [])
  let supplied : GenericFnDecl := {definition := {reader with typedPostcondition := implPost,body := implBody}}
  let call := RVal.instance (.member app "read" [] []) [.val (.nat argument)] [] []
  let client := caller argument
  let main := {client with
    typedPostcondition := if certified then client.typedPostcondition else none
    body := some (blk [Litmus.letv "r" (.int 32) call,.ret (.copy (.loc "r")) []])}
  return {
    traits := [{name := "Read",members := [declared]}],
    impls := [{name := "read32",application := app,members := [supplied]}],fns := [main]}

private def sharedRequirement (argument : Nat) (certified := true) : Program :=
  let f := {reader with
    params := [⟨"x",.shr,.int 32⟩], retMode := .shr, body := some (.returnPlace (.loc "x") []),
    typedPostcondition := reader.typedPostcondition.map fun p => {p with requirement := some pre}}
  let client := caller argument
  let main := {client with
    typedPostcondition := if certified then client.typedPostcondition else none
    body := some (blk [
      Litmus.letv "x" (.int 32) (.use (.nat argument)),
      .holdCall "view" "read" [.shr (.loc "x")] [] [],
      Litmus.letv "r" (.int 32) (.use (.copy (.loc "view"))),
      .release "view", .ret (.copy (.loc "r")) []])}
  {fns := [f,main]}

private def unitCall (argument : Nat) (samePlace := false) : Program := Id.run do
  let u : T := .constant "PUnit" [1]
  let entry (term : T) : T := .lam n (.lam u (.lam u term))
  let read : FnDecl := {
    name := "read",
    params := [⟨"x", .val, .int 32⟩, ⟨"shared", .shr, .unit⟩, ⟨"exclusive", .mut, .unit⟩],
    ret := .int 32, body := some (blk [
      .drop (.loc "exclusive"), .assign (.loc "exclusive") (.use (.copy (.loc "shared"))),
      .ret (.copy (.loc "x")) []]),
    typedPostcondition := some {
      requirement := some (entry (eq7 (.bound 2))),
      condition := entry (.lam u (.lam n (eq7 (.bound 0)))),
      proof := entry (.lam (eq7 (.bound 2)) (.bound 0))}}
  let first := [n,seven].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let rest : T := .lam u (.lam n (.lam (eq7 (.bound 0)) (.bound 0)))
  let remaining : T := .pi u (.pi n (.pi (eq7 (.bound 0)) (eq7 (.bound 1))))
  let certificate := [eq7 (.nat (toString argument)),remaining,first,rest].foldl ProofKernel.Term.app
    (.constant "And.intro" [])
  let input := if samePlace then "s" else "m"
  let client : FnDecl := {
    name := "main", ret := .int 32,
    body := some (blk [
      Litmus.letv "s" .unit (.use .unit), Litmus.letv "m" .unit (.use .unit),
      Litmus.letv "r" (.int 32) (Litmus.call "read" [.val (.nat argument),.shr (.loc "s"),.mut (.loc input)]),
      .end_ "m", .end_ "s", .ret (.copy (.loc "r")) []]),
    typedPostcondition := some {condition := .lam n (eq7 (.bound 0)), proof := certificate}}
  return {fns := [read,client]}

def tests : List Litmus.Test := Id.run do
  let checked := {reader with typedPostcondition := reader.typedPostcondition.map fun p => {p with requirement := some pre}}
  let altered := {checked with body := some (.seq (.assign (.loc "x") (.use (.nat 8))) (.ret (.copy (.loc "x")) []))}
  let malformed := {checked with typedPostcondition := checked.typedPostcondition.map fun p => {p with requirement := some n}}
  let untyped := {caller 8 with typedPostcondition := none}
  let independent : FnDecl := {name := "unrelated",ret := .int 32,body := some (.ret (.nat 19) [])}
  let badInterface := reader.typedPostcondition.map fun p => {p with requirement := some n}
  let badMember := {reader with body := none,typedPostcondition := badInterface}
  return [
    {name := "unit borrow coexists with typed requirement", rule := "core.check.call", accept := true,
      prog := unitCall 7, run := some (.returned "7")},
    {name := "unit borrow cannot discharge typed requirement", rule := "core.check.call", accept := false,
      prog := unitCall 8},
    {name := "typed requirement cannot justify overlapping unit borrows", rule := "core.check.call", accept := false,
      prog := unitCall 7 true},
    {name := "a shared accessor checks its requirement and supplies its guarantee",rule := "core.check.call",accept := true,
      prog := sharedRequirement 7,run := some (.returned "7")},
    {name := "a shared accessor rejects a requirement at a different argument",rule := "core.check.call",accept := false,
      prog := sharedRequirement 8},
    {name := "borrowing a contracted place requires a certified caller",rule := "core.check.call",accept := false,
      prog := sharedRequirement 7 false},
    {name := "trait member requires a proof at its actual argument",rule := "core.check.instance",accept := true,
     prog := memberCall 7,run := some (.returned "7")},
    {name := "trait member rejects an unmet typed requirement",rule := "core.check.instance",accept := false,prog := memberCall 8},
    {name := "trait implementation cannot omit its typed requirement",rule := "core.check.instance",accept := false,
     prog := memberCall 7 none},
    {name := "trait member rejects a caller without a requirement certificate",rule := "core.check.instance",accept := false,
     prog := memberCall 7 (some pre) false},
    {name := "unused abstract trait member must declare a proposition requirement",rule := "core.check.generic-logic",
     accept := false,prog := {traits := [{name := "Bad",members := [{definition := badMember}]}]}},
    {name := "borrowed ticket and typed proof both reach a direct call", rule := "core.check.call", accept := true,
     prog := borrowedRequirement 7 0 true},
    {name := "typed proof cannot replace a missing borrowed ticket", rule := "core.check.call", accept := false,
     prog := borrowedRequirement 7 0 false},
    {name := "typed proof cannot change the index of a borrowed ticket", rule := "core.check.call", accept := false,
     prog := borrowedRequirement 7 1 true},
    {name := "borrowing a ticket does not discharge the typed proof", rule := "core.check.call", accept := false,
     prog := borrowedRequirement 8 0 true},
    {name := "caller uses the checked final model after a mutable call",rule := "fn.contract.final",accept := true,
     prog := mutableCall 42 42,run := some (.returned "42")},
    {name := "mutable contract rejects the wrong final store",rule := "fn.contract.final",accept := false,
     prog := mutableCall 7 42},
    {name := "mutable call cannot retain the old current model",rule := "fn.contract.final",accept := false,
     prog := mutableCall 42 7},
    {name := "assigning the call result replaces the mutable final",rule := "fn.contract.final",accept := false,
     prog := mutableCall 42 42 true},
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
