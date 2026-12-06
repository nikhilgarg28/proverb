import Proverb.Litmus
import Proverb.SharedProjection
import Proverb.MutablePayload

open Proverb Proverb.Litmus

namespace MutablePayloadTests

private def parent : StorageAddress := .field (.root 0 (.loc "owner")) "choice"
private def initial := ({} : MState).bind "owner" (.own (.struct [
  ("choice", .enum "Both" [.int 3, .int 4]), ("spare", .int 9)]))

private def update (st : MState) (i : Nat) (value : Int) :=
  MutablePayload.editAt st parent "Both" i fun _ => pure (.int value)

private def observe (first second : Nat) : Run String := do
  let st ← update initial first (if first == 0 then 7 else 42)
  let st ← update st second (if second == 0 then 7 else 42)
  return (← readAddress st (.root 0 (.loc "owner"))).show

#guard (observe 0 1).toOption == (observe 1 0).toOption
#guard (observe 0 1).toOption == some "{choice: Both(7, 42), spare: 9}"
#guard !(update initial 2 42).isOk
#guard !(MutablePayload.editAt initial parent "Other" 0 (fun _ => pure (.int 7))).isOk
#guard !(MutablePayload.editAt initial (.root 0 (.loc "owner")) "Both" 0 (fun _ => pure (.int 7))).isOk
#guard !(MutablePayload.editAt initial parent "Both" 0 (fun _ => stuck "failed field update")).isOk
#guard !(modifyAddress initial (.payload parent "Both" 0) (fun _ => pure (.int 42))).isOk

end MutablePayloadTests

namespace ProjectTests
open SharedProjection

private def packet : Val := .struct [("slot", .enum "Full" [.arr [.int 7, .int 42]]),
  ("other", .enum "Full" [.arr [.int 42, .int 7]])]
private def items : Path := .payload (.field .here "slot") "Full" 0
private def selected : Path := .elem (.range items 1 2) 0
private def view : View 5 := ⟨.root 0 (.loc "p"), packet, rfl⟩

private theorem itemsSelected : Selects packet items (.arr [.int 7, .int 42]) :=
  .payload (.field .here rfl) rfl

private theorem valueSelected : Selects packet selected (.int 42) :=
  .elem (.range itemsSelected (by decide) (by decide)) rfl

-- A selector through both a variant and a bounded range keeps the key.
private def projected : View 5 := view.project selected valueSelected rfl

-- The address the selector returned must match the witnessed path, even
-- when another part of the same allocation contains the same value.
private def sibling : Path := .elem (.payload (.field .here "other") "Full" 0) 0
#guard (view.projectAt? selected (selected.address view.address)).isSome
#guard (view.projectAt? selected (sibling.address view.address)).isNone
#guard (view.projectAt? selected (selected.address (.root 1 (.loc "p")))).isNone
private def reproject (p : Path) : Option (View 5) :=
  view.projectAt? p (p.address view.address)
#guard (reproject (.field .here "absent")).isNone
#guard (reproject (.payload (.field .here "slot") "Empty" 0)).isNone
#guard (reproject (.payload (.field .here "slot") "Full" 1)).isNone
#guard (reproject (.range items 2 1)).isNone
#guard (reproject (.range items 0 3)).isNone
#guard (reproject (.range items 2 2)).isSome
#guard (reproject (.elem (.range items 1 2) 1)).isNone
private def partlyMoved : View 5 := ⟨view.address, .struct [("slot", .empty)], rfl⟩
#guard (partlyMoved.projectAt? (.field .here "slot") (.field view.address "slot")).isNone

private def state : MState := ({} : MState).bind "p" (.own packet)

example : readAddress state projected.address = .ok (.int 42) :=
  valueSelected.read (st := state) (root := view.address) (by rfl)

-- A different sibling, an inactive tag, reading past the selected extent,
-- and a reversed range cannot supply the witness for this projection.
private theorem impossibleSelection (path : Path) (value : Val)
    (different : readAddress state (path.address view.address) ≠ .ok value) :
    ¬ Selects packet path value := fun selection =>
  different (selection.read (st := state) (root := view.address) (by rfl))

example : ¬ Selects packet selected (.int 7) :=
  impossibleSelection _ _ (by
    intro h
    change (Except.ok (ε := Fail) (Val.int 42)) = .ok (.int 7) at h
    injection h with same
    injection same with numbers
    omega)
example : ¬ Selects packet (.payload (.field .here "slot") "Empty" 0) (.arr []) :=
  impossibleSelection _ _ (by intro h; contradiction)
example : ¬ Selects packet (.elem (.range items 1 2) 1) (.int 42) :=
  impossibleSelection _ _ (by intro h; contradiction)
example : ¬ Selects packet (.range items 2 1) (.arr []) :=
  impossibleSelection _ _ (by intro h; contradiction)

private def worldAt (k : Nat) : Resource.World LifetimeResource.Piece :=
  { ledger := fun i => if i = k then [.live] else [], issued := [k] }

example : projected.Readable (worldAt 5) state :=
  view.project_readable ⟨⟨[], by rfl⟩, by rfl⟩ valueSelected rfl

-- A live contribution elsewhere cannot authorize reading this projection.
example : ¬ projected.Readable (worldAt 6) state := by
  rintro ⟨⟨rest, live⟩, _⟩
  have member := live.mem_iff.mpr (List.mem_cons_self (a := LifetimeResource.Piece.live) (l := rest))
  change LifetimeResource.Piece.live ∈ ([] : List LifetimeResource.Piece) at member
  cases member

/-- Take the address from the Core call after its stack frame has gone away.
Both possible inputs have the same type, contents and outer storage root. -/
def returnedSelector : IO Unit := do
  let pair := Ty.named "Pair"
  let selector : FnDecl := {
    name := "choose", params := [⟨"p", .shr, pair⟩, ⟨"first", .val, .bool⟩],
    ret := u32, retMode := .shr,
    body := some (.caseE (cp "first") (.cons "true" [] (.returnPlace (.field "p" "a") [])
      (.cons "false" [] (.returnPlace (.field "p" "b") []) .nil))) }
  let program : Program := {
    structs := [{name := "Pair", plain := true, fields := [("a",u32),("b",u32)]}], fns := [selector] }
  unless (checkProgram program).isOk do throw (IO.userError "the selector must check in Core")
  let fields := Val.struct [("a", .int 7), ("b", .int 42)]
  let outer := StorageAddress.root 0 (.loc "outer")
  let parent : View 5 := ⟨.field outer "original", fields, rfl⟩
  let sibling := StorageAddress.field outer "other"
  let st := ({} : MState).bind "outer" (.own (.struct [("original",fields),("other",fields)]))
  let st := (st.bind "input" (.ref parent.address)).bind "other" (.ref sibling)
  for (first, field, expected) in [(true,"a",7),(false,"b",42)] do
    let run : Run Bool := do
      let args (subject : String) : List Arg := [.shr (.loc subject), .val (.bool first)]
      let (.ref address, after) ← callFn program 100 "choose" (args "input") st | return false
      let some result := parent.projectReturned? address | return false
      let .int observed ← readCell after result.address | return false
      let .int captured := result.captured | return false
      let (.ref other, _) ← callFn program 100 "choose" (args "other") st | return false
      return result.address == .field parent.address field && observed == expected &&
        captured == expected && (parent.projectReturned? other).isNone &&
        (parent.projectReturned? outer).isNone
    unless run.toOption == some true do throw (IO.userError s!"wrong returned selector for {field}")

/-- A payload selected through a shared arm binding still addresses the
    caller's storage after the callee's alias and stack frame are gone. -/
def returnedPayload : IO Unit := do
  let selector : FnDecl := {
    name := "selectPayload", params := [⟨"input", .shr, .named "Packet"⟩],
    ret := u32, retMode := .shr,
    body := some (.casePlace .shareBound (.loc "input")
      (.cons "Pair" ["first","second"] (.returnPlace (.loc "second") [])
        (.cons "Single" ["only"] (.returnPlace (.loc "only") []) .nil))) }
  let program : Program := {
    enums := [{name := "Packet", variants := [("Pair",[u32,u32]),("Single",[u32])]}],
    fns := [selector] }
  unless (checkProgram program).isOk do throw (IO.userError s!"invalid shared payload return: {repr (checkProgram program)}")
  let owned := { selector with params := [⟨"input", .val, .named "Packet"⟩] }
  if (checkProgram { program with fns := [owned] }).isOk then
    throw (IO.userError "returned a payload of a by-value parameter")
  for (tag,fields,index) in [("Pair", [Val.int 42,.int 42], 1), ("Single", [.int 42], 0)] do
    let packet := Val.enum tag fields
    let root := StorageAddress.root 0 (.loc "outer")
    let view : View 5 := ⟨.field root "packet", packet, rfl⟩
    let st := ({} : MState).bind "outer" (.own (.struct [("packet",packet)]))
    let st := st.bind "argument" (.ref view.address)
    let run : Run Bool := do
      let (.ref addr, after) ← callFn program 100 "selectPayload" [.shr (.loc "argument")] st
        | return false
      let some result := view.projectReturned? addr | return false
      let .int observed ← readCell after result.address | return false
      let .int captured := result.captured | return false
      return addr == .payload view.address tag index && observed == 42 && captured == observed
    unless run.toOption == some true do throw (IO.userError s!"wrong returned payload for {tag}")

/-- Model a Ref whose original extent is already a proper subslice. -/
def returnedSliceElement : IO Unit := do
  let selector : FnDecl := {
    name := "at", params := [⟨"s", .shr, .slice u32⟩, ⟨"i", .val, u32⟩], ret := u32, retMode := .shr,
    needsP := [Term.mk2 "lt" (.var "i") (.app (.const "len") (.var "s"))],
    body := some (.returnPlace (.elem (.loc "s") (.loc "i")) []) }
  let p : Program := { fns := [selector] }
  unless (checkProgram p).isOk do throw (IO.userError s!"slice selector: {repr (checkProgram p)}")
  let root := StorageAddress.root 0 (.loc "data")
  let st := ({} : MState).bind "data" (.own (.arr [.int 42,.int 1,.int 42,.int 7]))
  let run : Run Bool := do
    let outer ← argPlace st (.range (.loc "data") (.lit 1) (.lit 4))
    let st := st.bind "outer" (.ref outer)
    let inner ← argPlace st (.range (.loc "outer") (.lit 1) (.lit 2))
    let st := st.bind "inner" (.ref inner)
    let view : View 5 := ⟨inner, .arr [.int 42], rfl⟩
    let (.ref addr, st) ← callFn p 100 "at" [.shr (.loc "inner"), .val (.nat 0)] st | return false
    let some projected := view.projectReturned? addr | return false
    let .int found ← readCell st projected.address | return false
    let outside := view.projectReturned? (.elem root 0)
    let tooFar := argPlace st (.elem (.loc "inner") (.lit 1))
    return found == 42 && outside.isNone && !tooFar.isOk
  unless run.toOption == some true do throw (IO.userError "returned slice extent or storage changed")

end ProjectTests

private def dispatch (mode : Mode) (yes no : Stmt) (binds : List String := []) : Stmt :=
  .casePlace (.borrow mode) (.loc "r") (.cons "Ok" [] yes (.cons "Err" binds no .nil))

private def dispose : Stmt :=
  .caseE (mv "r") (.cons "Ok" [] .skip (.cons "Err" ["ticket"]
    (blk [letv "unit" .unit (call "redeem" [.val (mv "ticket")]), .end_ "unit", .end_ "ticket"]) .nil))

private def withTicket (body : List Stmt) : Program :=
  prog u32 ([letv "ticket0" Ticket (call "mint" []), letv "r" Res (.enum "Res" "Err" [mv "ticket0"])] ++ body)

private def inspectParam (parameter borrow : Mode) : Program :=
  withFns [{
    name := "inspect"
    params := [⟨"r", parameter, Res⟩]
    ret := u32
    body := some (dispatch borrow (.ret (.nat 3) []) (.ret (.nat 42) []))}]

private def rejected (name : String) (p : Program) (reason : String) : IO Unit := do
  match checkProgram p with
  | .error e => unless e.contains reason do throw (IO.userError s!"{name}: {e}")
  | .ok _ => throw (IO.userError s!"{name}: unexpectedly accepted")

/-- A reborrow retains the original storage, every enclosing field and the
extent of a slice. Its index is the one evaluated when it was borrowed. -/
private def projectedPlaces : IO Unit := do
  let state := ({} : MState).bind "record" (.own (.struct [
    ("pair", .struct [("data", .arr [.int 3,.int 7,.int 9]), ("keep", .int 5)])]))
  let run : Run Bool := do
    let pair ← argPlace state (.field "record" "pair")
    let st := {state with stack := state.stack.push [("p", .ref pair)]}
    let array ← argPlace st (.field "p" "data")
    let st := st.bind "a" (.ref array)
    let slice ← argPlace st (.range (.loc "a") (.lit 1) (.lit 2))
    let st := (st.bind "s" (.ref slice)).bind "i" (.own (.int 0))
    let idx ← argPlace st (.loc "i")
    let st := st.bind "idx" (.ref idx)
    let nested ← argPlace st (.range (.loc "s") (.lit 0) (.lit 1))
    let st := st.bind "nested" (.ref nested)
    let cell ← argPlace st (.elem (.loc "nested") (.loc "idx"))
    let st := st.bind "cell" (.ref cell)
    let st ← writePlace st (.loc "i") (.int 2)
    let st ← writePlace st (.loc "cell") (.int 42)
    let .arr values ← readPlace st (.field "p" "data") | return false
    let .int keep ← readPlace st (.field "p" "keep") | return false
    let outOfBounds := readPlace st (.elem (.loc "s") (.lit 1))
    let oversize := argPlace st (.range (.loc "s") (.lit 0) (.lit 2))
    let empty ← argPlace st (.range (.loc "s") (.lit 1) (.lit 1))
    let st := st.bind "empty" (.ref empty)
    return values.map Val.show == ["3","42","9"] && keep == 5 &&
      (← lenOfPlace st (.loc "empty")) == 0 && !outOfBounds.isOk && !oversize.isOk &&
      !(writePlace st (.elem (.loc "empty") (.lit 0)) (.int 1)).isOk
  unless run.toOption == some true do throw (IO.userError "projected storage or slice extent changed")

private def sharedPayloads : IO Unit := do
  let dispatch (names : List String) (body : Stmt) :=
    Stmt.casePlace .shareBound (.loc "r") (.cons "Ok" [] .skip (.cons "Err" names body .nil))
  let program (body : Stmt) := withTicket [dispatch ["t"] body, dispose, .ret (.nat 42) []]
  let valid := program (blk [.hold "view" .shr (.loc "t"), .release "view", .release "t"])
  unless (checkProgram valid).isOk && runMain valid == .returned "42" do
    throw (IO.userError s!"shared payload or subsequent consumption failed: {repr (checkProgram valid)}")
  rejected "the parent cannot move while its payload is shared" (program dispose) "held by &"
  rejected "a shared payload cannot move" (program (letv "stolen" Ticket (.use (mv "t")))) "held by &"
  rejected "an exclusive reborrow of a shared payload rejects"
    (program (.hold "ex" .mut (.loc "t"))) "held by &"
  rejected "a shared payload has to be released before return" (program (.ret (.nat 9) [])) "still in force"
  rejected "payload bindings cannot shadow the scrutinee"
    (withTicket [dispatch ["r"] .abort, dispose, .ret (.nat 0) []]) "already declared"

private def distinctPayloadOrigins : IO Unit := do
  let ty := Ty.named "Either"
  let program := { (prog u32 [
    letv "e" ty (.enum "Either" "Left" [.nat 3]),
    .casePlace .shareBound (.loc "e") (.cons "Left" ["x"] .skip (.cons "Right" ["x"] .skip .nil)),
    letv "result" u32 (.use (cp "x")), .release "x", .ret (mv "result") [] ])
    with enums := [{name := "Either", plain := true, variants := [("Left", [u32]), ("Right", [u32])]}] }
  unless !(checkProgram program).isOk do throw (IO.userError "distinct payload holds joined")

/-- Temporary projections keep the parent only until the last tag is captured.
A later guard can replace the parent without changing which tag was observed. -/
private def releaseAfterTag : IO Unit := do
  let leaf := Ty.named "Signal"
  let envelope := Ty.named "Envelope"
  let program (release : Bool) (exclusive := false) : Program := Id.run do
    let finish := if exclusive then [Stmt.release "outer"] else []
    let branch (answer : Nat) := blk <|
      (if release then [Stmt.release "sibling", .release "slot"] else [.release "slot"]) ++ finish ++
      [.drop (.loc "envelope"), .assign (.loc "envelope") (.enum "Envelope" "Empty" []), .ret (.nat answer) []]
    let inner := Stmt.casePlace .shr (.loc "slot")
      (.cons "On" [] (branch 42) (.cons "Off" [] (branch 7) .nil))
    let parent := if exclusive then "outer" else "envelope"
    let capture := Stmt.casePlace .shareBound (.loc parent)
      (.cons "Packet" ["slot", "sibling"] inner (.cons "Empty" [] (blk (finish ++ [.ret (.nat 0) []])) .nil))
    return { (prog u32 ([letv "inside" leaf (.enum "Signal" "On" []),
        letv "envelope" envelope (.enum "Envelope" "Packet" [mv "inside", .nat 3])] ++
        (if exclusive then [Stmt.hold "outer" .mut (.loc "envelope")] else []) ++ [capture]))
      with enums := [{name := "Signal", plain := true, variants := [("On", []), ("Off", [])]},
        {name := "Envelope", plain := true, variants := [("Packet", [leaf, u32]), ("Empty", [])]}] }
  let good := program true
  unless (checkProgram good).isOk && runMain good == .returned "42" do
    throw (IO.userError s!"tag capture and release: {repr (checkProgram good)}")
  let mutable := program true true
  unless (checkProgram mutable).isOk && runMain mutable == .returned "42" do
    throw (IO.userError s!"capturing through an exclusive hold: {repr (checkProgram mutable)}")
  rejected "a sibling projection still keeps the parent" (program false) "held by &"

/-- Replacing an owned binding evaluates the replacement before ending the
old binding. Core checks whether its linear contents have been transferred. -/
private def replaceOwned : IO Unit := do
  let replace (fromOwner : Bool) := withTicket [
    letv "rhs" Res (if fromOwner then .use (mv "r") else .enum "Res" "Ok" []),
    .end_ "r", .var "r" Res, .assign (.loc "r") (.use (mv "rhs")),
    dispose, .ret (.nat 42) []]
  let moved := replace true
  unless (checkProgram moved).isOk && runMain moved == .returned "42" do
    throw (IO.userError s!"restore a moved owner: {repr (checkProgram moved)}")
  rejected "replacement abandons the original ticket" (replace false) "end r: it still holds a value that cannot be discarded"

def main : IO Unit := do
  ProjectTests.returnedSelector
  ProjectTests.returnedPayload
  ProjectTests.returnedSliceElement
  replaceOwned
  releaseAfterTag
  distinctPayloadOrigins
  projectedPlaces
  sharedPayloads
  let assign (n : Nat) := Stmt.assign (.loc "seen") (.use (.nat n))
  let first := dispatch .shr (assign 1) (assign 2)
  let second := dispatch .mut (assign 3) (assign 42)
  let p := withTicket [.var "seen" u32, first, .drop (.loc "seen"), second, dispose, .ret (cp "seen") []]
  unless (checkProgram p).isOk && runMain p == .returned "42" do
    throw (IO.userError s!"inspecting twice before consuming: {repr (checkProgram p)}, {repr (runMain p)}")
  -- Keep the whole on Ok. On Err transfer exactly the one ticket to its consumer.
  let keep := blk [dispose, .ret (.nat 1) []]
  let take := blk [letv "done" .unit (call "redeem" [.val (mv "t")]), .ret (.nat 42) []]
  let mixed (place : Place) (yes no : Stmt) := Stmt.casePlace .moveBound place
    (.cons "Ok" [] yes (.cons "Err" ["t"] no .nil))
  let runMixed := withTicket [mixed (.loc "r") keep take]
  unless (checkProgram runMixed).isOk && runMain runMixed == .returned "42" do
    throw (IO.userError s!"arm-specific ownership failed: {repr (checkProgram runMixed)}")
  rejected "a binding arm cannot consume both the original and the payload"
    (withTicket [mixed (.loc "r") keep (blk [dispose, take])]) "not whole"
  rejected "a binding arm must account for its linear payload"
    (withTicket [mixed (.loc "r") keep (.ret (.nat 0) [])]) "cannot be discarded"
  rejected "a binding arm cannot move through a shared parameter"
    (withFns [{
      name := "inspect"
      params := [⟨"r", .shr, Res⟩]
      ret := u32
      body := some (mixed (.loc "r") (.ret (.nat 1) []) take)}]) "held by &"
  for mode in [Mode.shr,.mut] do
    unless (checkProgram (inspectParam mode mode)).isOk do throw (IO.userError "valid borrowed parameter")
  rejected "a shared parameter cannot be exclusively inspected" (inspectParam .shr .mut) "exclusively accessible"
  rejected "a borrowed case cannot bind a payload by value"
    (withTicket [dispatch .shr .skip .skip ["forged"], dispose, .ret (.nat 0) []]) "payload aliases"
  rejected "a mutable dispatch conflicts with a live shared hold"
    (withTicket [.hold "alias" .shr (.loc "r"), second, .release "alias", dispose, .ret (.nat 0) []]) "held by &"
  rejected "a shared dispatch conflicts with a live exclusive hold"
    (withTicket [.hold "alias" .mut (.loc "r"), first, .release "alias", dispose, .ret (.nat 0) []]) "held by &mut"
  rejected "a consumed scrutinee cannot be inspected"
    (withTicket [dispose, first, .ret (.nat 0) []]) "whole place"
  rejected "a borrowed case cannot omit a tag"
    (withTicket [.casePlace .shr (.loc "r") (.cons "Err" [] .skip .nil), dispose, .ret (.nat 0) []]) "no arm"
  rejected "a borrowed case cannot reuse a tag"
    (withTicket [.casePlace .shr (.loc "r") (.cons "Ok" [] .skip (.cons "Ok" [] .skip .nil)), dispose,
      .ret (.nat 0) []]) "duplicate arm"
  rejected "value mode cannot be smuggled through a borrowed case"
    (withTicket [dispatch .val .skip .skip, dispose, .ret (.nat 0) []]) "requires & or &mut"
  rejected "reading the tag leaves the owned payload obligation in force"
    (withTicket [dispatch .shr .skip .skip, .ret (.nat 0) []]) "r still holds a value"
  -- A value match opens the envelope. The inner case reads the captured
  -- payload's discriminant; both tags share the same enclosing variant.
  let nested (tag : String) : Program := {
    (prog u32 [letv "inside" (.named "Signal") (.enum "Signal" tag []),
      letv "envelope" (.named "Envelope") (.enum "Envelope" "Packet" [mv "inside"]),
      .caseE (mv "envelope") (.cons "Packet" ["slot"]
        (.casePlace .shr (.loc "slot")
          (.cons "On" [] (.ret (.nat 42) []) (.cons "Off" [] (.ret (.nat 7) []) .nil))) .nil)])
    with enums := [{name := "Signal", plain := true, variants := [("On", []), ("Off", [])]},
                   {name := "Envelope", variants := [("Packet", [.named "Signal"])]}] }
  for (tag, answer) in [("On", "42"), ("Off", "7")] do
    let p := nested tag
    unless (checkProgram p).isOk && runMain p == .returned answer do
      throw (IO.userError s!"nested tag {tag}: {repr (checkProgram p)}, {repr (runMain p)}")
  for width in [1,2,3,4,5] do
    let tags := (List.range width).map (fun i => s!"V{i}")
    for selected in tags do
      let decl : EnumDecl := {name := "Tags",variants := tags.map (fun t => (t,[]))}
      let mk (order : List String) := {
        (prog u32 [letv "r" (.named "Tags") (.enum "Tags" selected []),
          .casePlace .shr (.loc "r") (order.foldr (fun tag rest =>
            .cons tag [] (.ret (.nat (tags.idxOf tag)) []) rest) .nil)]) with
        enums := [ {decl with plain := true} ] ++ base.enums}
      for order in [tags,tags.reverse] do
        let sample := mk order
        unless (checkProgram sample).isOk && runMain sample == .returned (toString (tags.idxOf selected)) do
          throw (IO.userError s!"wrong branch for {selected} in {order}")
      rejected "a generated omitted tag must reject" (mk (tags.erase selected)) "no arm"
      rejected "a generated duplicate tag must reject" (mk (tags ++ [selected])) "duplicate arm"
  IO.println "borrowed enum cases: repeated tag inspection, checked modes, payload ownership and coverage passed"
