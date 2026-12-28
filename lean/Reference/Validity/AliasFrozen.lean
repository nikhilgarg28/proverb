import Reference.Validity.AliasCases

/-! The index at this binding denotes zero. Evaluating the same expression later would denote one. The two projections read different storage. The write through the alias updates the first projection even if the current expression denotes the second. -/
namespace Reference.Validity.AliasFrozen
open AliasCases AliasStore AliasNormal AliasFocus AliasExecute AliasCall
open BundleIndex

-- spec: values.alias values.alias.fixed values.alias.exclusive
abbrev Pair := Option (Option Nat) × Option (Option Nat)

-- spec: values.alias values.alias.fixed values.alias.exclusive
def location (_ : Nat) : List Fixed → Lens Pair (Option (Option Nat))
  | [.elem ⟨_,.literal 0⟩] => first _ _
  | _ => second _ _

-- spec: values.alias values.alias.fixed values.alias.exclusive
def indexed : Site Pair (Option Nat) := ⟨⟨0,[.elem 9]⟩,.atom 1,.exclusive,location⟩

-- spec: values.alias values.alias.fixed values.alias.exclusive
def now : Context (Option Nat) Nat := scalar Nat .exclusive

-- spec: values.alias values.alias.fixed values.alias.exclusive
def later : Context (Option Nat) Nat := {now with env := fun _ => .literal 1}

-- spec: values.alias values.alias.fixed values.alias.exclusive
def pre := [use (AliasCell.Act.assign 7),use (.look .proof)]

-- spec: values.alias values.alias.fixed values.alias.exclusive
def result (x : Nat) := output now (arg indexed.path x) pre [] ⟨some 7,[none,some 7]⟩ 7

-- spec: values.alias values.alias.fixed values.alias.exclusive
theorem changed (x y : Nat) :
    (AliasStore.stage now indexed (block now pre [])).check (some (some x),some (some y)) =
      .ok ⟨(some (some 7),some (some y)),result x⟩ := by
  refine writeback now pre [] indexed _ ⟨some 7,[none,some 7]⟩ 7 (arg indexed.path x) rfl ?_
  apply done _ _ _ _ (some x)
  · exact (AliasBind.entered ..).mp rfl
  · exact ⟨_,_,rfl⟩
  · simp [pre,BundleExtent.Stays,use,AliasProgram.stamp,BundleExtent.Crosses]
  · exact (AliasBody.computed ..).mp rfl
  · rfl

-- spec: values.alias values.alias.fixed values.alias.exclusive
theorem selected (x y : Nat) :
    let store : Pair := (some (some x),some (some y))
    let r := (place now indexed).put store (some (some 7))
    (place later indexed).get r = some (some y) ∧
    (location (result x).name.actual.root (result x).name.saved).get r = some (some 7) ∧
    (result x).name.saved = [.elem ⟨9,.literal 0⟩] := ⟨rfl,rfl,rfl⟩

-- spec: values.alias.exclusive
def openIndex (xs : List Nat) (i : Nat) :=
  AliasBind.enter SepCases.solve [] (fun _ => .literal i) 1 2 .exclusive
    ⟨⟨0,[.elem 9]⟩,.atom 1,.exclusive,xs[i]?⟩

-- spec: values.alias.exclusive
theorem index_bound (xs : List Nat) (i : Nat) :
    openIndex xs i = .error () ↔ ¬ i < xs.length := by
  unfold openIndex
  by_cases h : i < xs.length
  · rw [List.getElem?_eq_getElem h]
    exact iff_of_false (by intro e; cases e) (fun n => n h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    exact iff_of_true rfl h

-- spec: values.alias.exclusive
theorem unchecked (xs : List Nat) :
    ¬∀ i, ∃ o, openIndex xs i = .ok o := by
  intro ok
  obtain ⟨_,h⟩ := ok xs.length
  rw [(index_bound ..).mpr (Nat.lt_irrefl _)] at h
  cases h

end Reference.Validity.AliasFrozen
