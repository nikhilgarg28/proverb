import Reference.Validity.WrittenEnd
import Reference.Validity.DropGeneric
import Reference.Validity.DropExamples

/-! Shelf, Socket and the two instantiations of first. In these
projections each permission is represented by one identity and
there is no aliasing between shared and mutable permissions. -/
namespace Reference.Validity.DropCases
open DropStatus DropHeader DropInstance DropExamples

-- spec: values.drop.param core.check.drop-def
def relaxed : Parameter := ⟨⟨true,.unrestricted⟩,[]⟩

-- spec: values.drop.param core.check.drop-def
def unitParam : Parameter := ⟨⟨true,.unitResult⟩,[]⟩

-- spec: values.drop.param core.check.drop-def
def shelf (p : Parameter) : Input := ⟨[relaxed],[p],[.slot 0],.mutable⟩

-- spec: values.drop.param core.check.drop-def
theorem shelf_header :
    DropHeader.check (shelf unitParam) = .ok ⟨[unitParam],.owned⟩ ∧
    DropHeader.check (shelf ⟨⟨true,.method⟩,[]⟩) = .ok ⟨[⟨⟨true,.method⟩,[]⟩],.owned⟩ ∧
    DropHeader.check (shelf {unitParam with fixed := [.other 7]}) = .error () ∧
    DropHeader.check (shelf {unitParam with fixed := [.needsMut 0]}) = .error () ∧
    DropHeader.check (shelf {unitParam with fixed := [.needs 0]}) = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: values.drop.param core.check.drop-def
theorem unchanged_header :
    let p : Parameter := ⟨⟨false,.unrestricted⟩,[.other 0]⟩
    let q : Parameter := ⟨⟨false,.unrestricted⟩,[]⟩
    let i : Input := ⟨[p],[p],[.slot 0],.mutable⟩
    DropHeader.check i = .ok ⟨[p],.owned⟩ ∧
    DropHeader.check {i with binders := [], head := [.concrete 8]} = .error () ∧
    DropHeader.check {i with declared := [q]} = .error () ∧
    DropHeader.check {i with binders := [q]} = .error () ∧
    DropHeader.check ⟨[q,q],[q,q],[.slot 1,.slot 0],.mutable⟩ = .error () ∧
    DropHeader.check {i with receiver := .owned} = .error () ∧
    DropHeader.check {i with binders := [⟨⟨false,.method⟩,[.other 0]⟩]} = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: values.drop.param core.check.drop-def
theorem reordered :
    let b := unitParam.base
    let p : Parameter := ⟨b,[.other 1,.other 2]⟩
    let q : Parameter := ⟨b,[.other 2,.other 1]⟩
    DropHeader.check ⟨[p],[q],[.slot 0],.mutable⟩ = .ok ⟨[q],.owned⟩ := rfl

-- spec: values.drop.param values.drop.call
def permissions : Option Contract → List Nat
  | none => []
  | some c => c.sharedParts ++ c.mutableParts

-- spec: values.drop.param values.drop.call
theorem let_go (x : Nat) :
    DropGeneric.Uniform invoke permissions x 0 unitParam.base (.lose .exit) ∧
    WrittenEnd.finish invoke [0,1] x [x] (select [unitParam] file [some file]) .letGo =
      .ok (.called ⟨.written file,x,.moved,[0,1]⟩) := by
  refine ⟨(DropGeneric.bounded _ _ _ _ .unitResult (by decide) _).mpr ?_,rfl⟩
  intro c _
  exact ⟨_,fun _ h => h,rfl⟩

-- spec: values.drop.param values.drop.call
theorem missing (x : Nat) :
    ¬ DropGeneric.Uniform invoke (fun _ => []) x 0 unitParam.base (.lose .exit) := by
  intro all
  obtain ⟨_,h,_⟩ := (DropGeneric.bounded _ _ _ _ .unitResult (by decide) _).mp all
    arena (.unit rfl)
  cases h 2 (List.mem_singleton.mpr rfl)

-- spec: values.drop.param
theorem gives_required (ps : List Nat) :
    let c : Contract := ⟨ps,[],false⟩
    DropBound.allows ⟨true,.method⟩ (some c) = true ∧
      select [unitParam] file [some c] = none := ⟨rfl,rfl⟩

-- spec: values.drop.param values.drop.contract
theorem into_item (x : Nat) (c : Contract) (u : c.givesUnit = true) :
    let as := [none]
    WrittenEnd.finish invoke [] x [x] (select [unitParam] c as) .takeApart =
      .ok (.apart [x] []) ∧
    select [unitParam] c [some c] = some c ∧
    ¬ WrittenEnd.Ends invoke [] x [x] (some c) .takeApart (.apart [x] []) := by
  have no : ¬ Fits [unitParam] [none] := by rw [← applicable]; decide
  have yes : Fits [unitParam] [some c] := .cons ((DropBound.gives _).mpr ⟨_,rfl,u⟩) .nil
  exact ⟨(WrittenEnd.split_iff ..).mpr no,
    (WrittenEnd.specializes invoke [] x [x] _ c _ _ no yes).2⟩

-- spec: values.drop.param values.drop.contract values.drop.call
theorem no_fallback (x : Nat) :
    let m := select [unitParam] arena [some arena]
    WrittenEnd.finish invoke [] x [x] m .letGo = .error () ∧
    WrittenEnd.finish invoke [] x [x] m .takeApart = .error () ∧
    WrittenEnd.finish invoke [2] x [x] m .takeApart = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: values.drop.param values.drop.discard
theorem ticket (x : Nat) :
    let m := select [unitParam] file [none]
    classify m = .linear ∧ WrittenEnd.finish invoke [0,1] x [x] m .letGo = .error () :=
  ⟨rfl,rfl⟩

-- spec: values.drop.param values.drop.discard
theorem socket (k : Nat) (fd ptr : Nat) :
    let m := select [unitParam] file [none]
    let fs := [ScopeEnd.Tree.whole .plain fd,.whole .plain ptr]
    classify m = .linear ∧ FieldCleanup.plan
      (.opened (duty .written m) (parent .written m k) (fun _ => k) fs) = none ∧
    WrittenEnd.finish invoke [0,1] k [fd,ptr] m .letGo = .error () :=
  ⟨rfl,by rw [FieldCleanup.plan]; rfl,rfl⟩

-- spec: values.drop.param values.drop.call
theorem first (allocator x y : Nat) :
    let c : Contract := ⟨[],[allocator],true⟩
    let p := fun v a => DropUse.pipeline invoke [allocator] v 7 unitParam.base a
    (p x (.transfer .result)).check (some c) = .ok (.sent .result x [allocator]) ∧
    (p y (.lose .exit)).check (some c) =
      .ok (.ended .exit ⟨.dictionary 7 c,y,.moved,[allocator]⟩) := by
  dsimp only
  rw [DropUse.composed,DropUse.composed]
  have ok : DropBound.Admits unitParam.base (some ⟨[],[allocator],true⟩) :=
    (DropBound.gives _).mpr ⟨_,rfl,rfl⟩
  exact ⟨⟨ok,.send⟩,ok,.drop (.marked (by decide) rfl) ⟨fun _ h => h,rfl⟩⟩

end Reference.Validity.DropCases
