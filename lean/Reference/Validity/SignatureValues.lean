import Reference.Validity.CallbackScope

/-! Specialization of an ordered signature. Values are identities
for logical values or for observations of ordinary operands. An
external name retains its ordinary environment interpretation.
The optional lookup is kept visible until the scope theorem proves
that every slot read actually has a value. -/
namespace Reference.Validity.SignatureValues
open SignatureRefs SignatureRows
open VersionRead (Tree refs subst)

-- spec: fn.closure.generic fn.closure.result
abbrev Outer := Nat → Nat

-- spec: fn.closure.generic fn.closure.result
def read (e : Outer) (vs : List Nat) : Root → Option Nat
  | .outer n => some (e n)
  | .slot j => vs[j]?

-- spec: fn.closure.generic fn.closure.result fn.closure.type
abbrev Operand := Nat × Part (Option Nat)

-- spec: fn.closure.generic fn.closure.result fn.closure.type
def specialize (e : Outer) (vs : List Nat) (s : Slot) : Part (Option Nat) :=
  ⟨s.mode,s.kind,subst (read e vs) s.type⟩

-- spec: fn.param.scope fn.closure.generic fn.closure.result
theorem total (e : Outer) (vs : List Nat) (x : Slot)
    (prior : ∀ j, Root.slot j ∈ refs x.type → j < vs.length) :
    ∀ r ∈ refs x.type, ∃ v, read e vs r = some v := by
  intro r m
  cases r with
  | outer => exact ⟨_,rfl⟩
  | slot j => exact ⟨_,List.getElem?_eq_getElem (prior j m)⟩

-- spec: fn.param.scope fn.closure.generic fn.closure.result
theorem stable (e : Outer) (vs rest : List Nat) (x : Slot)
    (prior : ∀ j, Root.slot j ∈ refs x.type → j < vs.length) :
    specialize e (vs ++ rest) x = specialize e vs x := by
  unfold specialize
  have same : subst (read e (vs ++ rest)) x.type = subst (read e vs) x.type := by
    rw [VersionRead.agree]
    intro r m
    cases r with
    | outer => rfl
    | slot j => exact List.getElem?_append_left (prior j m)
  rw [same]

-- spec: fn.closure.generic fn.closure.result
theorem relevant (e : Outer) (vs ws : List Nat) (x : Slot)
    (m : Root.slot j ∈ refs x.type) (different : vs[j]? ≠ ws[j]?) :
    specialize e vs x ≠ specialize e ws x := by
  intro eq
  have same := congrArg Part.type eq
  exact different ((VersionRead.agree (read e vs) (read e ws) x.type).mp same _ m)

variable (e : Outer)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
inductive Applies : List Nat → List Slot → List Nat → List Operand → Prop where
  | nil : Applies pre [] [] []
  | next : Applies (pre ++ [v]) xs vs os →
      Applies pre (x :: xs) (v :: vs) ((v,specialize e pre x) :: os)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def applyRows (pre : List Nat) : List Slot → List Nat → Except Unit (List Operand)
  | [],[] => .ok []
  | x :: xs,v :: vs =>
    (applyRows (pre ++ [v]) xs vs).map ((v,specialize e pre x) :: ·)
  | _,_ => .error ()

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem applied (pre : List Nat) (xs : List Slot) (vs : List Nat) (os : List Operand) :
    applyRows e pre xs vs = .ok os ↔ Applies e pre xs vs os := by
  constructor
  · induction xs generalizing pre vs os with
    | nil => cases vs <;> intro a <;> cases a; exact .nil
    | cons x xs ih =>
      cases vs with
      | nil => intro a; cases a
      | cons v vs =>
        rw [applyRows]
        cases h : applyRows e (pre ++ [v]) xs vs <;> intro a <;> cases a
        exact .next (ih _ _ _ h)
  · intro h
    induction h with
    | nil => rfl
    | next _ ih => rw [applyRows,ih]; rfl

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def stage (pre : List Nat) (xs : List Slot) :=
  Stage.ofDecision (applyRows e pre xs) (Applies e pre xs) (applied e pre xs)

-- spec: fn.closure.generic fn.closure.result fn.closure.type
theorem supplied (h : Applies e pre xs vs os) :
    vs.length = xs.length ∧ os.map Prod.fst = vs := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | next _ ih => rw [List.length_cons,List.length_cons,List.map_cons,ih.1,ih.2]; exact ⟨rfl,rfl⟩

-- spec: fn.closure.generic fn.closure.result fn.closure.type fn.param.scope
theorem batch (scope : Binds s i rows xs) (prior : Earlier i s) (pre : List Nat)
    (size : pre.length = i) (vs : List Nat) (os : List Operand) :
    Applies e pre xs vs os ↔
      vs.length = xs.length ∧ os = vs.zip (xs.map (specialize e (pre ++ vs))) := by
  induction scope generalizing pre vs os with
  | done =>
    cases vs with
    | nil =>
      constructor
      · intro h; cases h; exact ⟨rfl,rfl⟩
      · rintro ⟨_,rfl⟩; exact .nil
    | cons =>
      constructor
      · intro h; cases h
      · rintro ⟨h,_⟩; cases h
  | @next s y i rows xs x a b ih =>
    cases vs with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨h,_⟩; cases h
    | cons v vs =>
      have same := stable e pre (v :: vs) (fill x y)
        (fun j m => by rw [size]; exact past a prior m)
      have len : (pre ++ [v]).length = i+1 := by rw [List.length_append,size]; rfl
      have tail := ih (extended prior x.name) (pre ++ [v]) len vs
      simp only [List.append_assoc,List.singleton_append] at tail
      rw [List.map_cons,List.zip_cons_cons,same,List.length_cons,List.length_cons,Nat.succ.injEq]
      constructor
      · intro h; cases h with
        | next g =>
          obtain ⟨l,rfl⟩ := (tail _).mp g; exact ⟨l,rfl⟩
      · rintro ⟨l,rfl⟩; exact .next ((tail _).mpr ⟨l,rfl⟩)

end Reference.Validity.SignatureValues
