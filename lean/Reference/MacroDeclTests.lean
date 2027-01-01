import Reference.MacroDemand

namespace Reference.MacroDecls.Tests

-- A written empty implementation and a splice of zero items publish
-- the same member list. Other empty sequence categories still fail.
#guard assemble .items [] == some []
#guard assemble .items [⟨.items, []⟩] == some []
#guard assemble .items [⟨.fields, []⟩] == none

private def registry : Derivers := fun t => if t < 3 then some (10 + t) else none
#guard generatedDerivers registry [1] [] == some ([1], [11])
#guard generatedDerivers registry [1] [2] == some ([1], [11, 12])
#guard generatedDerivers registry [1] [1] == none
#guard generatedDerivers registry [1] [4] == none

private def seed : Header := ⟨⟨3, 0, "seed"⟩, 1⟩
private def imported : Header := ⟨⟨7, 0, "helper"⟩, 2⟩
private def method : Header := ⟨⟨3, 0, "answer"⟩, 3⟩
private def other : Header := ⟨⟨4, 0, "answer"⟩, 3⟩
private def alternate : Header := ⟨⟨3, 1, "answer"⟩, 3⟩
private def p : Plan := {
  written := [seed]
  imports := [imported]
  requests := [⟨8, [seed]⟩, ⟨1, [imported]⟩]
  pending := [method.slot]
}
private def a : Output := ⟨0, method, 42⟩
private def b : Output := ⟨0, other, 12⟩
private def c : Output := ⟨1, alternate, 8⟩
private def first : Batch := ⟨[a], [other]⟩
private def second : Batch := ⟨[b, c], []⟩
private def answers := complete (complete empty 1 second) 8 first
private def run (plan : Plan) (r : Results) : Sum Error Snapshot :=
  match publish plan r with
  | .ok s => .inr s
  | .error e => .inl e

-- A subject bound applies at the use even when its result has no
-- members. The header can be written or supplied later in this batch.
private def unused : Plan := { p with pending := [] }
private def bounded := complete answers 8 (some ⟨[], [other]⟩)
#guard run unused bounded == .inr ⟨[(1, b), (1, c)]⟩
#guard run {unused with requests := [⟨8, []⟩]} bounded == .inl (.requirement 8 other)
#guard run {unused with requests := [⟨8, []⟩], written := [seed, other]} bounded == .inr ⟨[]⟩

-- Different scopes and namespaces, same spelling. A forward reference
-- from a written declaration and a requirement on the later output.
#guard run p answers == .inr ⟨[(8, a), (1, b), (1, c)]⟩
#guard run p answers == run p (complete (complete empty 8 first) 1 second)
#guard run p (complete answers 1 none) == .inl (.failed 1)
#guard run p (complete empty 8 first) == .inl (.absent 1)
#guard run p (complete answers 1 (some ⟨[a], []⟩)) == .inl (.collision 1 method.slot)
#guard run p (complete answers 1 (some ⟨[b, {c with localKey := 0}], []⟩)) ==
  .inl (.duplicateOutput 1)
#guard run {p with written := [seed, method]} answers == .inl (.collision 8 method.slot)
#guard run {p with requests := [⟨8, []⟩, ⟨8, []⟩]} answers == .inl .duplicateSite

-- Neither a direct read of another output nor a transitive read through
-- a written signature can be satisfied by the current package's workers.
#guard run {p with requests := [⟨8, [other]⟩, ⟨1, []⟩]} answers == .inl (.early 8)
#guard run {p with requests := [⟨8, [seed, other]⟩, ⟨1, []⟩]} answers == .inl (.early 8)
#guard run p (complete answers 1 (some ⟨[{b with header := {other with signature := 4}}], []⟩)) ==
  .inl (.requirement 8 other)

-- Stale answers are never brought forward from removed uses.
#guard run {p with requests := [⟨1, []⟩]} answers == .inl (.missing method.slot)
#guard run {p with requests := [⟨8, []⟩]} answers == .inl (.requirement 8 other)
#guard run {p with requests := [], pending := []} answers == .inr ⟨[]⟩
#guard (publish p answers).toOption.map Snapshot.interface ==
  (publish p (complete answers 8 (some ⟨[{a with body := 43}], [other]⟩))).toOption.map Snapshot.interface

private def methods : List Shared := [⟨"answer", 3, 42⟩]
private def two := complete (complete empty 1 (instantiate 4 methods)) 8 (instantiate 3 methods)
#guard run p two == .inr ⟨[(8, a), (1, {b with body := 42})]⟩
#guard run {p with pending := [⟨5, 0, "answer"⟩]} two == .inl (.missing ⟨5, 0, "answer"⟩)
#guard run p (complete two 1 (instantiate 3 methods)) == .inl (.collision 1 method.slot)

#guard (mount .either ⟨3, .record, [2]⟩ methods).isSome
#guard (mount .either ⟨3, .variants, [1, 2]⟩ methods).isSome
#guard (mount .structOnly ⟨3, .variants, []⟩ methods).isNone
#guard (mount .enumOnly ⟨3, .record, []⟩ methods).isNone
#guard (mount .enumOnly ⟨3, .variants, []⟩ methods).isSome
#guard (mount .either ⟨3, .union, []⟩ methods).isNone

#guard (fieldCount ⟨1, []⟩ 3 4).2.body == 0
#guard (fieldCount ⟨2, ["x", "y"]⟩ 3 4).2.body == 2
#guard (fieldCount ⟨2, ["x", "y"]⟩ 3 4).1 == (fieldCount ⟨2, ["z"]⟩ 3 4).1
#guard (fieldCount ⟨2, ["x"]⟩ 3 4).1 != (fieldCount ⟨1, ["x"]⟩ 3 4).1
#guard (fieldCount ⟨2, ["x"]⟩ 3 4).1 != (fieldCount ⟨2, ["x"]⟩ 3 5).1

private def site : Generated := ⟨7, 2, 9⟩
#guard (getters site "get_" []).isEmpty
#guard (getters site "get_" [⟨"x", 1⟩, ⟨"y", 2⟩]).map (·.name) == ["get_x", "get_y"]
#guard (getter site "get_" ⟨"x", 1⟩ 0).identity != (getter site "get_" ⟨"y", 1⟩ 0).identity
#guard (getter site "get_" ⟨"x", 1⟩ 0).identity == (getter site "get_" ⟨"x", 2⟩ 3).identity

section
open Demand

-- The same member may be requested at two distinct source sites.
private def req := Demand.Request.mk 1 7 5
private def pos := Position.projected req 3 0
example : ¬queued pos 4 req [.request pos req, .supply (.projected ⟨2,7,5⟩ 3 0) 4] := by
  simp [queued_iff, pos, req]
example : ¬queued (.function 1 0) 4 req [.request (.function 1 0) req, .supply (.function 2 0) 4] := by
  simp [queued_iff]
example : queued pos 4 req [.supply pos 4, .request pos req] := by
  simp [queued]
example : queued pos 4 req [.request pos req, .supply pos 4] := by
  simp [queued]
example : ¬queued pos 4 req [.request (.function 3 0) req, .supply pos 4] := by
  simp [queued_iff, pos]
example : ¬queued pos 4 req [.request pos ⟨1,8,5⟩, .supply pos 4] := by
  simp [queued_iff, req]

end

-- The first call has the same function ID but cannot stand in for
-- the second. Only dictionary 2 reaches the forbidden declaration.
private def dispatch : Calls HelperUse
  | ⟨0,[some 2]⟩ => [.localHelper ⟨1,[]⟩]
  | ⟨1,[]⟩ => [.generated 7]
  | _ => []

example : Allowed 7 [⟨0,[some 1]⟩] dispatch := by
  intro i path
  have only : i = ⟨0,[some 1]⟩ := by
    induction path with
    | root mem => simpa using mem
    | step _ edge ih => simp [ih, dispatch] at edge
  simp [only, dispatch]

example : ¬Allowed 7 [⟨0,[some 1]⟩,⟨0,[some 2]⟩] dispatch := by
  intro ok
  have root : Reached [⟨0,[some 1]⟩,⟨0,[some 2]⟩] dispatch ⟨0,[some 2]⟩ := .root (by simp)
  exact ok ⟨1,[]⟩ (.step root (by simp [dispatch])) (by simp [dispatch])

private def chain : Calls Nat
  | 0 => [.localHelper 1]
  | 1 => [.localHelper 2]
  | _ => [.generated 7]

example : ¬Allowed 7 [0] chain := by
  intro h
  have r0 : Reached [0] chain 0 := .root (by simp)
  have r1 : Reached [0] chain 1 := .step r0 (by simp [chain])
  have r2 : Reached [0] chain 2 := .step r1 (by simp [chain])
  exact h 2 r2 (by simp [chain])

example : Allowed 9 [0] chain := by
  intro id _
  cases id with
  | zero => simp [chain]
  | succ n => cases n <;> simp [chain]

-- Both definitions call helper 0. Duplicating a call is harmless.
private def both : Nat → List Nat := fun _ => [0]
private def repeated : Nat → List Nat := fun m => if m == 0 then [0, 0] else [0]

example (ok : Allowed 9 ([0, 1].flatMap both) chain) :
    Allowed 9 ([0, 1].flatMap repeated) chain := by
  apply reuse_quote_helpers ok _ (fun _ _ => rfl)
  intro m _ i
  unfold repeated both
  split <;> simp

-- Retaining either call keeps the forbidden generated read reachable.
example : ¬Allowed 7 ([[], [0]].flatten) chain := by
  intro ok
  have start : Reached ([[], [0]].flatten) chain 0 := .root (by simp)
  have next := Reached.step (j := 1) start (by simp [chain])
  exact ok 2 (.step next (by simp [chain])) (by simp [chain])

-- Once the last call disappears, helper 0 is no longer a root.
example : Allowed 7 ([[], []].flatten) chain := by
  intro i path
  exfalso
  induction path with
  | root mem => simp at mem
  | step _ _ ih => exact ih

private def viewName : Spelling := .concat .input (.constant "View")
private def wrapName : Spelling := .concat (.constant "New") viewName
#guard renderParts "A" (viewName.emit []) == "AView"
#guard renderParts "B" (wrapName.emit []) == "NewBView"
#guard renderParts "x" ((Spelling.concat .input .input).emit []) == "xx"
#guard (headerOf (· != "fn") 3 5 [none] "fn").isNone
#guard (headerOf (· != "fn") 3 5 (viewName.emit []) "A") == some ⟨⟨3, 1, "AView"⟩, 5⟩

private def recordView : Template := ⟨.record, viewName, 5⟩
private def choice : Template := ⟨.variants, .input, 6⟩
#guard admits .items []
#guard !(admits (.one .record) [])
#guard !(admits (.one .record) [choice])
#guard !(admits (.one .variants) [choice, choice])
#guard admits (.one .variants) [choice]
#guard expandHeaders (· != "fn") 3 "fn" .items [recordView, choice] == none
#guard expandHeaders (· != "fn") 3 "A" .items [recordView, choice] ==
  some [⟨⟨3, 1, "AView"⟩, 5⟩, ⟨⟨3, 1, "A"⟩, 6⟩]

private def function : Template := ⟨.function, .input, 9⟩
#guard admits (.one .function) [function]
#guard !(admits (.one .variants) [function])
#guard expandHeaders (fun _ => true) 3 "A" .items [choice, function] ==
  some [⟨⟨3, 1, "A"⟩, 6⟩, ⟨⟨3, 0, "A"⟩, 9⟩]


#guard assemble .fields [⟨.fields, []⟩, ⟨.single .field, [5]⟩, ⟨.fields, [2, 1]⟩] == some [5, 2, 1]
#guard assemble .variants [⟨.variants, [5, 6]⟩, ⟨.single .variant, [5]⟩] == none
#guard assemble (.single .field) [⟨.fields, [2]⟩] == none
#guard assemble .items [⟨.items, [1, 3]⟩, ⟨.single (.item .function), [2]⟩] == some [1, 3, 2]


private def copyAndTest : List FieldTemplate := [⟨"copy_", none⟩, ⟨"has_", some 1⟩]
#guard emitFields copyAndTest [⟨"x", 2⟩, ⟨"y", 3⟩] ==
  [⟨"copy_x", 2⟩, ⟨"has_x", 1⟩, ⟨"copy_y", 3⟩, ⟨"has_y", 1⟩]
#guard emitFields copyAndTest [] == []

private def selectedFields : List FieldSelection := [⟨"a", 1, [3, 2]⟩, ⟨"b", 0, []⟩]
private def wrapField (k t : Nat) := 10 * t + k
#guard placeFields wrapField [⟨"x", 1⟩, ⟨"y", 4⟩] selectedFields ==
  some [⟨"a", 423⟩, ⟨"b", 1⟩]
#guard placeFields wrapField [⟨"x", 1⟩, ⟨"y", 5⟩] selectedFields ==
  some [⟨"a", 523⟩, ⟨"b", 1⟩]
#guard placeFields wrapField [⟨"x", 1⟩] selectedFields == none
#guard placeFields wrapField [⟨"x", 1⟩, ⟨"y", 5⟩] (selectedFields ++ selectedFields) == none

private def firstGetter := getter site "get_" ⟨"x", 2⟩ 0
#guard moveGetter firstGetter site "get_" ⟨"x", 2⟩ 1 == some (getter site "get_" ⟨"x", 2⟩ 1)
#guard moveGetter firstGetter site "get_" ⟨"x", 1⟩ 1 == none
#guard moveGetter firstGetter site "get_" ⟨"y", 2⟩ 1 == none

private def subjectType : Slot := ⟨4, 1, "Option"⟩
private def callerTypes (s : Slot) : Option Nat :=
  if s == subjectType then some 17 else none
#guard placeFieldType callerTypes subjectType [8, 2] == some (.apply 8 (.apply 2 (.value 17)))
#guard placeFieldType callerTypes subjectType [] == some (.value 17)
#guard placeFieldType callerTypes ⟨1, 1, "Option"⟩ [8, 2] == none

private def appends : List AppendField :=
  [⟨0, ⟨"", none⟩⟩, ⟨1, ⟨"other_", none⟩⟩, ⟨0, ⟨"has_", some 1⟩⟩]
#guard emitFields (writesFor 0 appends) [⟨"id", 2⟩, ⟨"active", 3⟩] ==
  [⟨"id", 2⟩, ⟨"has_id", 1⟩, ⟨"active", 3⟩, ⟨"has_active", 1⟩]
#guard emitFields (writesFor 1 appends) [⟨"id", 2⟩] == [⟨"other_id", 2⟩]
#guard emitFields (writesFor 2 appends) [⟨"id", 2⟩] == []


private def idSlot : FieldOrigin := ⟨4, 3, 17⟩
private def slotPlan : FieldPlan := ⟨idSlot, "slot_", [8]⟩
#guard checkSelector [slotPlan] idSlot == some slotPlan
#guard checkSelector [slotPlan] {idSlot with receiver := 1} == none
#guard checkSelector [slotPlan] {idSlot with loopSite := 5} == none
#guard checkSelector [slotPlan] {idSlot with quotation := 2} == none
#guard checkSelector [] idSlot == none
#guard slots [slotPlan] [] == []
#guard slots [slotPlan] [⟨"x", 2⟩, ⟨"y", 1⟩] ==
  [⟨idSlot, "x", "slot_x", .apply 8 (.value 2)⟩, ⟨idSlot, "y", "slot_y", .apply 8 (.value 1)⟩]

private def offer (r : Registration) : Option Nat :=
  (register (fun _ => 2) (fun _ => some 7) (fun _ => none) r).bind (· 7)
#guard offer ⟨2, 7, 33⟩ == some 33
#guard offer ⟨1, 7, 33⟩ == none
#guard offer ⟨2, 9, 33⟩ == none
-- Registering an entry leaves unrelated trait identities unavailable.
#guard ((register (fun _ => 2) (fun _ => some 7) (fun _ => none) ⟨2, 7, 33⟩).bind (· 8)) == none

open Evidence

private def fieldTarget : Target := ⟨.field 7, fun t => [{other with signature := t}]⟩
private def payload : Handle := ⟨.field 7, 4, 12⟩
#guard Evidence.require 0 [1] payload none == none
#guard Evidence.require 0 [1] payload (some { fieldTarget with index := .expr }) == none
#guard Evidence.require 0 [1] payload (some { fieldTarget with index := .field 8 }) == none
#guard Evidence.require 0 [1] payload (some fieldTarget) ==
  some (⟨0, [1], payload, [{other with signature := 4}]⟩, 1)

section
open Initializers

private def pair : List Field := [⟨"x", 1⟩, ⟨"y", 1⟩]

#guard consume 7 0 [] [] == some []
#guard consume 7 0 pair (rebuild 7 0 pair) == some pair
#guard consume 7 0 pair (rebuild 7 0 (pair.take 1)) == none
#guard consume 7 0 [] (rebuild 7 0 pair) == none
#guard consume 7 0 pair (rebuild 7 0 pair.reverse) == none
#guard consume 7 0 pair (rebuild 7 0 [⟨"x", 2⟩, ⟨"y", 1⟩]) == none
#guard consume 7 0 pair (rebuild 8 0 pair) == none
#guard consume 7 0 pair [⟨7, 0, 0, ⟨"x", 1⟩⟩, ⟨7, 1, 0, ⟨"y", 1⟩⟩] == none
#guard consume 7 0 pair [⟨7, 0, 0, ⟨"x", 1⟩⟩, ⟨7, 0, 1, ⟨"y", 1⟩⟩] == none

end

end Reference.MacroDecls.Tests

namespace Reference.MacroDecls.ResultCount
#guard select [some 2, none, some 5] 3 0 9 == some 2
#guard select [some 2, none, some 5] 3 1 9 == none
#guard select [some 2, none, some 5] 2 2 9 == none
#guard select [some 2, none, some 5] 3 2 4 == none
#guard select [some 0] 1 0 0 == some 0
#guard (publish 2 [1, 3]).isSome
#guard (publish 3 [1, 3]).isNone
end Reference.MacroDecls.ResultCount
