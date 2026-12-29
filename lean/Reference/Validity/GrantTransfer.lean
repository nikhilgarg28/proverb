import Reference.Validity.GrantBundle

/-! Packing moves occurrences out of the holder's available list. Neither the ledger nor any charter changes. Disjoint packs can proceed in either order. Overlap cannot produce two successful owned results. -/
namespace Reference.Validity.GrantTransfer
open GrantShare (Slot)
open GrantFamily GrantBundle
variable {R : Nat → Type} (w : World R)

-- spec: perm.define
def remaining (q : Request) : World R :=
  { w with held := w.held.filter fun p => decide (p ∉ q.positions) }

-- spec: perm.define perm.deed
theorem available (q : Request) (p : Slot) :
    p ∈ (remaining w q).held ↔ p ∈ w.held ∧ p ∉ q.positions := by
  simp [remaining]

-- spec: perm.define perm.deed perm.invariant
theorem unchanged (q : Request) (h : Sound w) :
    Sound (remaining w q) ∧ (remaining w q).stores = w.stores := ⟨h,rfl⟩

-- spec: perm.define perm.deed
theorem selected (q : Request) (ok : Valid w q vs) :
    ∀ p ∈ q.positions, p ∈ w.held ∧ p ∉ (remaining w q).held := by
  have all : ∀ ps xs, Each (Owns w) ps xs → ∀ p ∈ ps, p ∈ w.held := by
    intro ps xs h
    induction h with
    | nil => simp
    | cons a _ ih =>
      intro p m
      exact (List.mem_cons.mp m).elim
        (fun e => e.symm ▸ (indexed w a).2.1) (ih p)
  exact fun p m => ⟨all _ _ ok.2.2 p m,fun h => ((available w q p).mp h).2 m⟩

-- spec: perm.define perm.deed
theorem retained (q : Request) (p : Slot) (v : Value R) :
    Owns (remaining w q) p v ↔ Owns w p v ∧ p ∉ q.positions := by
  constructor
  · rintro ⟨x,⟨e,t,h,k,s⟩,eq⟩
    obtain ⟨m,a⟩ := (available w q p).mp h
    exact ⟨⟨x,⟨e,t,m,k,s⟩,eq⟩,a⟩
  · rintro ⟨⟨x,⟨e,t,m,k,s⟩,eq⟩,a⟩
    exact ⟨x,⟨e,t,(available w q p).mpr ⟨m,a⟩,k,s⟩,eq⟩

-- spec: perm.define perm.deed
theorem separate (q r : Request) (vs : List (Value R)) :
    Valid (remaining w q) r vs ↔
      Valid w r vs ∧ ∀ p ∈ r.positions, p ∉ q.positions := by
  have parts (ps : List Slot) (xs : List (Value R)) :
      Each (Owns (remaining w q)) ps xs ↔
        Each (Owns w) ps xs ∧ ∀ p ∈ ps, p ∉ q.positions := by
    constructor
    · intro h
      induction h with
      | nil => exact ⟨.nil,by simp⟩
      | cons a _ ih =>
        have b := (retained w q _ _).mp a
        exact ⟨.cons b.1 ih.1,List.forall_mem_cons.mpr ⟨b.2,ih.2⟩⟩
    · rintro ⟨h,apart⟩
      induction h with
      | nil => exact .nil
      | cons a _ ih =>
        obtain ⟨head,rest⟩ := List.forall_mem_cons.mp apart
        exact .cons ((retained w q _ _).mpr ⟨a,head⟩) (ih rest)
  simp only [Valid,parts,and_assoc]
  rfl

-- spec: perm.define perm.deed
theorem commute (q r : Request) :
    remaining (remaining w q) r = remaining (remaining w r) q := by
  simp [remaining,List.filter_filter,Bool.and_comm]

-- spec: perm.define perm.deed
theorem both (q r : Request) (xs ys : List (Value R)) :
    (Valid w q xs ∧ Valid (remaining w q) r ys) ↔
      Valid w r ys ∧ Valid (remaining w r) q xs := by
  rw [separate,separate]
  exact ⟨fun ⟨x,y,ne⟩ => ⟨y,x,fun p a b => ne p b a⟩,
    fun ⟨y,x,ne⟩ => ⟨x,y,fun p a b => ne p b a⟩⟩

end Reference.Validity.GrantTransfer
