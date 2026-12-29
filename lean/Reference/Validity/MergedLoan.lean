import Reference.Validity.MergedPlace

/-! The ordinary argument judgment supplies a checked borrow of the
given type, including any grouping and separation checks within that
ordinary argument. Its slots are in passing order. Here we assemble
Core arguments and check one such argument against all the others. -/
namespace Reference.Validity.MergedLoan
open PermissionType MergedPlace
open UnitOperand (Borrow)

-- spec: core.check.merged
inductive Arg where
  | ordinary (k : Borrow) (t : Ty) (slots : List Path)
  | none
  | merged (a b : Arg)

-- spec: core.check.merged
inductive Plan where
  | actual (slots : List Path)
  | empty
  | pair (a b : Plan)

-- spec: core.check.merged perm.merged
def addresses : Plan → List Path
  | .actual ps => ps
  | .empty => []
  | .pair a b => addresses a ++ addresses b

-- spec: core.check.merged perm.tuple.parts
inductive Forms : Borrow → Ty → Arg → Plan → Prop where
  | ordinary : Forms k t (.ordinary k t ps) (.actual ps)
  | none : PermissionParts.Empty t → Forms k t .none .empty
  | pair : Forms .exclusive x a l → Forms .exclusive y b r →
      Forms .exclusive (.merged x y) (.merged a b) (.pair l r)

-- spec: core.check.merged perm.tuple.parts
def build (k : Borrow) (t : Ty) : Arg → Except Unit Plan
  | .ordinary j u ps =>
    if k = j ∧ PermissionNotation.code t = PermissionNotation.code u
    then .ok (.actual ps) else .error ()
  | .none => if PermissionParts.parts t = [] then .ok .empty else .error ()
  | .merged a b =>
    match k,t with
    | .exclusive,.merged x y =>
      match build .exclusive x a,build .exclusive y b with
      | .ok l,.ok r => .ok (.pair l r)
      | _,_ => .error ()
    | _,_ => .error ()

-- spec: core.check.merged perm.tuple.parts
theorem formed (k : Borrow) (t : Ty) (a : Arg) (p : Plan) :
    build k t a = .ok p ↔ Forms k t a p := by
  constructor
  · induction a generalizing k t p with
    | ordinary j u ps =>
      rw [build]
      split
      · rename_i h
        have eq := PermissionNotation.faithful _ _ h.2
        cases h.1; cases eq; intro e; cases e; exact .ordinary
      · intro e; cases e
    | none =>
      rw [build]
      split
      · intro h; cases h; exact .none ((PermissionParts.empty _).mp (by assumption))
      · intro h; cases h
    | merged a b l r =>
      cases k <;> cases t <;> simp only [build] <;> try (intro h; cases h)
      rename_i x y
      cases ha : build .exclusive x a <;> cases hb : build .exclusive y b <;>
        intro h <;> cases h
      exact .pair (l _ _ _ ha) (r _ _ _ hb)
  · intro h
    induction h with
    | ordinary => simp [build]
    | none h => simp [build, (PermissionParts.empty _).mpr h]
    | pair _ _ l r => rw [build,l,r]

-- spec: core.check.merged
def stage (k : Borrow) (t : Ty) := Stage.ofDecision (build k t) (Forms k t) (formed k t)

-- spec: core.check.merged core.check.apart
abbrev Others := List (Borrow × Path)

-- spec: core.check.merged core.check.apart
def Clear (k : Borrow) (os : Others) (p : Plan) :=
  ∀ q ∈ addresses p, ∀ o ∈ os,
    (k = .shared ∧ o.1 = .shared) ∨ DisjointPaths q o.2

-- spec: core.check.merged core.check.apart
def reserve (k : Borrow) (os : Others) (p : Plan) : Except Unit Plan :=
  if (addresses p).all fun q => os.all fun o =>
    (k == .shared && o.1 == .shared) || separate q o.2 then .ok p else .error ()

-- spec: core.check.merged core.check.apart
theorem reserved (k : Borrow) (os : Others) (p out : Plan) :
    reserve k os p = .ok out ↔ Clear k os p ∧ p = out := by
  unfold reserve
  split <;> rename_i h <;> simp only [List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,separated] at h
  · exact ⟨fun e => ⟨h,Except.ok.inj e⟩,fun e => congrArg _ e.2⟩
  · exact ⟨(by intro e; cases e),fun e => False.elim (h e.1)⟩

-- spec: core.check.merged core.check.apart
def separation (k : Borrow) (os : Others) :=
  Stage.ofDecision (reserve k os) (fun p out => Clear k os p ∧ p = out) (reserved k os)

-- spec: core.check.merged
def pipeline (k : Borrow) (t : Ty) (os : Others) :=
  (stage k t).thenDo (separation k os)

-- spec: core.check.merged core.check.apart
theorem checked (k : Borrow) (t : Ty) (os : Others) (a : Arg) (p : Plan) :
    (pipeline k t os).check a = .ok p ↔ Forms k t a p ∧ Clear k os p := by
  rw [Stage.accepts]
  change (∃ m, Forms k t a m ∧ Clear k os m ∧ m = p) ↔ _
  simp

-- spec: core.check.merged perm.merged core.check.apart
theorem across (os : Others) (l r : Plan) :
    Clear .exclusive os (.pair l r) ↔
      Clear .exclusive os l ∧ Clear .exclusive os r := by
  simp only [Clear,addresses,List.mem_append]
  constructor
  · intro h
    exact ⟨fun q m => h q (.inl m),fun q m => h q (.inr m)⟩
  · rintro ⟨a,b⟩ q (m|m)
    · exact a q m
    · exact b q m

-- spec: core.check.merged perm.merged
theorem pair (x y : Ty) (os : Others) (a b : Arg) (l r : Plan) :
    (pipeline .exclusive (.merged x y) os).check (.merged a b) = .ok (.pair l r) ↔
      (pipeline .exclusive x os).check a = .ok l ∧
      (pipeline .exclusive y os).check b = .ok r := by
  rw [checked,checked,checked,across]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    cases h with
    | pair a b => exact ⟨⟨a,h₁⟩,b,h₂⟩
  · rintro ⟨⟨a,h₁⟩,b,h₂⟩
    exact ⟨.pair a b,h₁,h₂⟩

-- spec: core.check.merged perm.merged core.check.apart
theorem outside {a : Arg} {p : Plan} {os : Others}
    (h : (pipeline .exclusive t os).check a = .ok p)
    (inUse : q ∈ addresses p) (elsewhere : (j,r) ∈ os) : DisjointPaths q r := by
  rcases ((checked ..).mp h).2 _ inUse _ elsewhere with bad | apart
  · cases bad.1
  · exact apart

-- spec: core.check.merged perm.tuple.parts
theorem nothing (t : Ty) (k : Borrow) (os : Others) :
    (pipeline k t os).check .none = .ok .empty ↔ PermissionParts.Empty t := by
  rw [checked]
  constructor
  · rintro ⟨h,_⟩
    cases h; assumption
  · exact fun h => ⟨.none h,by simp [Clear,addresses]⟩

-- spec: core.check.merged perm.tuple.parts fn.contract.unit
theorem temporary (h : PermissionParts.Empty t) (i : Nat) (k : Borrow) (os : Others) :
    UnitOperand.check i ⟨t,UnitOperand.mode k⟩ none =
      .ok (.borrow t k (.localSlot i ())) ∧
    (pipeline k t os).check .none = .ok .empty ∧ addresses .empty = [] :=
  ⟨UnitOperand.automatic h i k,(nothing ..).mpr h,rfl⟩

end Reference.Validity.MergedLoan
