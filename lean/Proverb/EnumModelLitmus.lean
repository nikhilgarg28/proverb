import Proverb.TypedPostconditionLitmus
import Proverb.RuntimeModel

namespace Proverb.EnumModelLitmus
open Litmus
abbrev Term := ProofKernel.Term
private def c (name : String) : Term := .constant name []
private def apps (f : Term) (xs : List Term) : Term := xs.foldl .app f
private def eq (ty left right : Term) : Term := apps (.constant "Eq" [1]) [ty,left,right]
private def refl (ty value : Term) : Term := apps (.constant "Eq.refl" [1]) [ty,value]

def sample (seed fault : Nat) : Program := Id.run do
  let name := s!"Choice{seed%13}"
  let ty := Ty.named name
  let n := seed*23%65536
  let declaration : EnumDecl := {
    name,copy := true,plain := true
    variants := [("Empty",[]),("One",[.int 32]),("Other",[.int 32])]
    modelOrigin := if seed%2 == 0 then none else some {name := s!"Source{seed%11}",arguments := [c "Int"]}}
  let p : Program := {enums := [declaration]}
  let .ok model := RuntimeModel.type p [] ty | return p
  let .ok promised := RuntimeModel.variantValue p [] ty
      (if fault == 1 then "Other" else "One") [.nat (toString (if fault == 2 then n+1 else n))] | return p
  let .ok actual := RuntimeModel.variantValue p [] ty "One" [.nat (toString n)] | return p
  let make : FnDecl := {
    name := "make",ret := ty
    body := some (blk [letv "x" ty (.enum name (if fault == 3 then "Other" else "One") [.nat n]),.ret (mv "x") []])
    typedPostcondition := some {
      condition := .lam model (eq model (.bound 0) promised)
      proof := if fault == 4 then c "True.intro" else refl model actual}}
  let keep : FnDecl := {
    name := "keep",params := [{name := "x",ty,mode := .val}],ret := ty
    body := some (.ret (mv "x") [])
    typedPostcondition := some {
      condition := .lam model (.lam model (eq model (.bound 0) (.bound 1)))
      proof := .lam model (refl model (.bound 0))}}
  let main : FnDecl := {
    name := "main",ret := .int 32
    body := some (blk [
      letv "x" ty (.call "make" [] [] []),
      letv "y" ty (.call "keep" [.val (mv "x")] [] []),
      .caseE (mv "y") (.cons "Empty" [] (.ret (.nat 0) [])
        (.cons "One" ["n"] (.ret (mv "n") [])
          (.cons "Other" ["n"] (.ret (.nat 99) []) .nil)))])}
  let p := {p with fns := [make,keep,main]}
  if fault == 5 then return {p with enums := [{declaration with modelOrigin := some {name := "Different"}}]}
  if fault == 6 then return {p with enums := [{declaration with modelOrigin := some {name,arguments := [c "False"]}}]}
  if fault == 7 then return {p with fns := [{make with body := some (blk [
      letv "x" ty (.enum name "One" [.bool true]),.ret (mv "x") []])},keep,main]}
  return p

private def unaryEdit (written : Nat) : Program := Id.run do
  let ty := Ty.named "Envelope"
  let p : Program := {enums := [{name := "Envelope", plain := true, variants := [("Full",[u32])]}]}
  let .ok model := RuntimeModel.type p [] ty | return p
  let ctor := RuntimeModel.variantValue p [] ty "Full"
  let .ok expected := ctor [.nat "42"] | return p
  let .ok observed := ctor [.bound 0] | return p
  let equation := eq model (.bound 1) observed
  let edit : FnDecl := {
    name := "edit", params := [⟨"p", .mut, ty⟩], ret := u32
    body := some (.casePlace .mut (.loc "p") (.cons "Full" ["v"] (blk [
      .drop (.loc "v"), .assign (.loc "v") (.use (.nat written)), .release "v", .ret (.nat 0) []]) .nil))
    typedPostcondition := some {
      condition := .lam model (.lam model (.lam (c "Nat") (eq model (.bound 1) expected)))
      proof := .lam model (.lam (c "Nat") (.lam equation (refl model expected)))}}
  return {p with fns := [edit, mainFn u32 [
    letv "p" ty (.enum "Envelope" "Full" [.nat 7]),
    letv "ignored" u32 (.call "edit" [.mut (.loc "p")] [] []),
    .caseE (mv "p") (.cons "Full" ["value"] (.ret (mv "value") []) .nil)]]}

def multiPayloadEdit (reverse : Bool) (written : Nat) (looped := false) : Program := Id.run do
  let ty := Ty.named "Envelope"
  let p : Program := {enums := [{
    name := "Envelope", plain := true, variants := [("Full",[u32,u32])]}]}
  let .ok model := RuntimeModel.type p [] ty | return p
  let ctor := RuntimeModel.variantValue p [] ty "Full"
  let .ok observed := ctor [.bound 1, .bound 0] | return p
  let .ok promised := ctor [.bound 3, .nat "42"] | return p
  let .ok restored := ctor [.bound 5, .nat "42"] | return p
  let equation := eq model (.bound 4) observed
  let nat := c "Nat"
  let bool := c "Bool"
  let branch (value : Bool) := eq bool (.bound 3) (c (if value then "Bool.true" else "Bool.false"))
  let goals := [true,false].map fun value => .pi (branch value) (eq model restored restored)
  let proofs := [true,false].map fun value => .lam (branch value) (refl model restored)
  let bodyProof := [nat,nat,equation].foldr ProofKernel.Term.lam
    (apps (c "And.intro") (goals ++ proofs))
  let bodyGoal := [nat,nat,equation].foldr ProofKernel.Term.pi (apps (c "And") goals)
  let proof := if looped then
    let proposition := ProofKernel.Term.sort 0
    let stepType := ProofKernel.Term.pi (c "True") (ProofLoop.shift 3 bodyGoal)
    let stepProof := ProofKernel.Term.lam (c "True") (ProofLoop.shift 3 bodyProof)
    let property := apps (c "And") [.bound 0,.pi (.bound 0) (ProofLoop.shift 3 bodyGoal)]
    let handler := ProofKernel.Term.pi proposition (.pi property (.bound 2))
    let package := apps (c "And.intro") [c "True",stepType,c "True.intro",stepProof]
    ProofKernel.Term.lam proposition (.lam handler (apps (.bound 0) [c "True",package]))
    else bodyProof
  let code := Stmt.casePlace .mut (.loc "p") (.cons "Full" ["left","right"] (blk [
    .drop (.loc "left"), .assign (.loc "left") (.use (mv "first")),
    .drop (.loc "right"), .assign (.loc "right") (.use (.nat written)),
    .release (if reverse then "right" else "left"),
    .caseE (cp "flag") (.cons "true" [] .skip (.cons "false" [] .skip .nil)),
    .release (if reverse then "left" else "right"), .ret (.nat 0) []]) .nil)
  let edit : FnDecl := {
    name := "edit", params := [⟨"p",.mut,ty⟩,⟨"first",.val,u32⟩,⟨"flag",.val,.bool⟩], ret := u32
    body := some (if looped then .loop "restore-loop" code else code)
    typedPostcondition := some {
      condition := .lam model (.lam nat (.lam bool (.lam model (.lam nat (eq model (.bound 1) promised)))))
      proof := [model,nat,bool].foldr ProofKernel.Term.lam proof}}
  return {p with fns := [edit, mainFn u32 [
    letv "p" ty (.enum "Envelope" "Full" [.nat 7,.nat 8]),
    letv "ignored" u32 (.call "edit" [.mut (.loc "p"),.val (.nat 11),.val (.bool false)] [] []),
    .caseE (mv "p") (.cons "Full" ["first","second"] (.ret (mv "second") []) .nil)]]}

private def exclusiveContract (stale : Bool) : Program := Id.run do
  let ty := Ty.named "Envelope"
  let p : Program := {enums := [{name := "Envelope", plain := true, variants := [("Full",[u32])]}]}
  let .ok model := RuntimeModel.type p [] ty | return p
  let ctor := RuntimeModel.variantValue p [] ty "Full"
  let .ok expected := ctor [.bound (if stale then 1 else 0)] | return p
  let .ok observed := ctor [.bound 0] | return p
  let nat := c "Nat"
  let select : FnDecl := {
    name := "select", params := [⟨"p", .mut, ty⟩], retMode := .mut, ret := u32
    body := some (.casePlace .mut (.loc "p") (.cons "Full" ["v"] (.returnPlace (.loc "v") []) .nil))
    typedPostcondition := some {
      condition := .lam model (.lam model (.lam nat (.lam nat (eq model (.bound 2) expected))))
      proof := .lam model (.lam nat (.lam (eq model (.bound 1) observed) (.lam nat (refl model observed))))}}
  return {p with fns := [select, mainFn u32 [
    letv "p" ty (.enum "Envelope" "Full" [.nat 7]),
    .holdCall "view" "select" [.mut (.loc "p")] [] [],
    .drop (.loc "view"), .assign (.loc "view") (.use (.nat 42)), .release "view",
    .caseE (mv "p") (.cons "Full" ["v"] (.ret (mv "v") []) .nil)]]}

private def callerRestoration (written : Nat) : Program := Id.run do
  let p := exclusiveContract false
  let ty := Ty.named "Envelope"
  let .ok model := RuntimeModel.type p [] ty | return p
  let .ok expected := RuntimeModel.variantValue p [] ty "Full" [.nat "42"] | return p
  let nat := c "Nat"
  let restored := eq model (.bound 0) expected
  let overwrite : FnDecl := {
    name := "overwrite", params := [⟨"p", .mut, ty⟩], ret := u32
    body := some (blk [
      .holdCall "v" "select" [.mut (.loc "p")] [] [], .drop (.loc "v"),
      .assign (.loc "v") (.use (.nat written)), .release "v", .ret (.nat 0) []])
    typedPostcondition := some {
      condition := .lam model (.lam model (.lam nat (eq model (.bound 1) expected)))
      proof := .lam model (.lam nat (.lam model (.lam restored (.bound 0))))}}
  return {p with fns := [p.fns.head!,overwrite,mainFn u32 [
    letv "p" ty (.enum "Envelope" "Full" [.nat 7]),
    letv "ignored" u32 (.call "overwrite" [.mut (.loc "p")] [] []),
    .caseE (mv "p") (.cons "Full" ["v"] (.ret (mv "v") []) .nil)]]}

private def guardedPayload (overwriteParent : Bool) (entry := 7) (written := 42) : Program :=
  let ty := Ty.named "Envelope"
  let fallback := blk [
    if overwriteParent then .drop (.loc "p") else .skip,
    letv "answer" u32 (.use (cp "v")), .release "v", .ret (mv "answer") []]
  {enums := [{name := "Envelope", plain := true, variants := [("Full",[u32]),("Empty",[])]}],
   fns := [mainFn u32 [
      letv "p" ty (.enum "Envelope" "Full" [.nat entry]),
      .casePlace .mut (.loc "p") (.cons "Full" ["v"] (blk [
        .drop (.loc "v"), .assign (.loc "v") (.use (.nat written)),
        letv "guard" .bool (.use (.bool false)),
        .caseE (cp "guard") (.cons "true" [] (blk [.release "v", .ret (.nat 0) []]) (.cons "false" [] fallback .nil))])
        (.cons "Empty" [] (.ret (.nat 0) []) .nil))]]}

private def clearAfterGuard (released : Bool) : Program :=
  let ty := Ty.named "Envelope"
  let clear := blk [.drop (.loc "p"), .assign (.loc "p") (.enum "Envelope" "Empty" [])]
  {enums := [{name := "Envelope", plain := true, variants := [("Full",[u32]),("Empty",[])]}],
   fns := [mainFn u32 [
      letv "p" ty (.enum "Envelope" "Full" [.nat 7]),
      letv "guard" .bool (.use (.bool false)),
      .casePlace .mut (.loc "p") (.cons "Full" ["v"] (blk [
        .drop (.loc "v"), .assign (.loc "v") (.use (.nat 31)),
        .caseE (cp "guard") (.cons "true" [] (.release "v")
          (.cons "false" [] (blk [if released then .release "v" else .skip,clear]) .nil))])
        (.cons "Empty" [] clear .nil)),
      .caseE (mv "p") (.cons "Full" ["n"] (.ret (mv "n") []) (.cons "Empty" [] (.ret (.nat 42) []) .nil))]]}

private def nestedMutation (outerFirst : Bool) (entry := 7) (written := 42) : Program :=
  let inner := Ty.named "Inner"
  let outer := Ty.named "Outer"
  let releases := if outerFirst then [Stmt.release "inner", .release "value"] else [.release "value", .release "inner"]
  {enums := [{name := "Inner", plain := true, variants := [("Item",[u32]),("None",[])]},
             {name := "Outer", plain := true, variants := [("Packed",[inner]),("Empty",[])]}],
   fns := [mainFn u32 [
     letv "original" inner (.enum "Inner" "Item" [.nat entry]),
     letv "outer" outer (.enum "Outer" "Packed" [mv "original"]),
     .casePlace .mut (.loc "outer") (.cons "Packed" ["inner"]
       (.casePlace .mut (.loc "inner") (.cons "Item" ["value"]
         (blk ([.drop (.loc "value"),.assign (.loc "value") (.use (.nat written))] ++ releases))
         (.cons "None" [] (.release "inner") .nil)))
       (.cons "Empty" [] .skip .nil)),
     .caseE (mv "outer") (.cons "Packed" ["unpacked"]
       (.caseE (mv "unpacked") (.cons "Item" ["value"] (.ret (mv "value") [])
         (.cons "None" [] (.ret (.nat 0) []) .nil)))
       (.cons "Empty" [] (.ret (.nat 0) []) .nil))]]}

def tests : List Test := [
  {name := "an exclusive nested payload restores both enum places", rule := "core.check.release",
   accept := true, prog := nestedMutation false, run := some (.returned "42")},
  {name := "a parent enum hold cannot be released before its child hold", rule := "core.check.release",
   accept := false, prog := nestedMutation true},
  {name := "a guard can release the payload before the wildcard replaces its parent", rule := "values.match.assign",
   accept := true, prog := clearAfterGuard true, run := some (.returned "42")},
  {name := "a wildcard cannot edit a parent with a remaining payload hold", rule := "core.check.release",
   accept := false, prog := clearAfterGuard false},
  {name := "a failed guard preserves its edit through a mutable payload alias", rule := "core.check.case",
   accept := true, prog := guardedPayload false, run := some (.returned "42")},
  {name := "a guard fallback cannot replace the parent of a held payload", rule := "core.check.case",
   accept := false, prog := guardedPayload true},
  {name := "the caller proves an exclusive accessor guarantee after release", rule := "fn.accessor.final",
   accept := true, prog := callerRestoration 42, run := some (.returned "42")},
  {name := "a caller restoration certificate rejects a changed write through the view", rule := "fn.accessor.final",
   accept := false, prog := callerRestoration 7},
  {name := "a mutable accessor proves restoration for any final payload", rule := "fn.accessor.final",
   accept := true, prog := exclusiveContract false, run := some (.returned "42")},
  {name := "a mutable accessor cannot restore its entry payload after arbitrary caller writes", rule := "fn.accessor.final",
   accept := false, prog := exclusiveContract true},
  {name := "a mutable enum payload proves its final enclosing variant", rule := "core.check.release",
   accept := true, prog := unaryEdit 42, run := some (.returned "42")},
  {name := "an old mutable payload certificate rejects a different write", rule := "core.check.release",
   accept := false, prog := unaryEdit 7},
  {name := "the released payload model remains scoped under a later guard", rule := "core.check.release",
   accept := true, prog := multiPayloadEdit false 42, run := some (.returned "42")},
  {name := "mutable sibling payloads restore in declaration order", rule := "core.check.release",
   accept := true, prog := multiPayloadEdit true 42, run := some (.returned "42")},
  {name := "a restoration certificate must include the latest sibling value", rule := "core.check.release",
   accept := false, prog := multiPayloadEdit false 7}] ++ (List.range 4).flatMap fun seed => (List.range 8).map fun fault => {
  name := s!"enum model {seed} certificate fault {fault}"
  rule := if fault == 0 then "types.logical.model.structural" else if fault == 7 then "core.check.construct" else "logic.theory"
  accept := fault == 0,prog := sample seed fault
  run := if fault == 0 then some (.returned (toString (seed*23%65536))) else none}

def generated (seed : Nat) : Program × Bool :=
  let index := seed / 2
  if seed % 7 == 0 then
    let valid := index % 3 != 0
    (multiPayloadEdit (index % 2 == 0) (if valid then 42 else index % 23), valid)
  else if seed % 2 == 0 then
    (sample (index/8+19) (index%8),index%8 == 0)
  else if index % 2 == 0 then
    let overlap := index % 3 == 1
    (guardedPayload overlap (index % 13) (index % 61 + 13), !overlap)
  else
    let outerFirst := index / 2 % 2 == 1
    (nestedMutation outerFirst (index % 13) (index % 61 + 13), !outerFirst)
def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,expected) := generated seed
    (checkProgram p (some env)).isOk == expected
end Proverb.EnumModelLitmus
