import Reference.Validity.AuxHead

/-! The ordinary access judgment supplies resolved uses, including reborrows and uses in local drops. This extra check applies only while the block is active. Giving a place away transfers ownership. A Body slot is an exclusive parameter of the body and permits ordinary reborrows. -/
namespace Reference.Validity.AuxRights
open AuxLookup BorrowSearch UnitOperand

-- spec: ops.using.needs
inductive Action where
  | lend (k : Borrow)
  | transfer
  deriving DecidableEq

-- spec: ops.using.needs
inductive Use where
  | place (id : Nat) (action : Action)
  | inside (index : Nat) (action : Action)
  deriving DecidableEq

-- spec: ops.using.needs
def loans (os : List Selection) := os.flatMap Selection.loans

-- spec: ops.using.needs
def Inside (os : List Selection) (i : Nat) :=
  ∃ o, os[i]? = some o ∧ ∃ t, o.types.body = some t

-- spec: ops.using.needs
def loan (os : List Selection) (i : Nat) : Option (Borrow × Nat) :=
  do let o ← os[i]?
     let t ← o.types.body
     return (.exclusive,t)

-- spec: ops.using.needs
theorem available (os : List Selection) (i : Nat) :
    (loan os i).isSome = true ↔ Inside os i := by
  unfold Inside loan
  cases os[i]? with
  | none => simp
  | some o => cases h : o.types.body <;> simp [h]

-- spec: ops.using.needs
theorem exclusive (os : List Selection) (i : Nat) (k : Borrow) (t : Nat) :
    loan os i = some (k,t) ↔ k = .exclusive ∧
      ∃ o, os[i]? = some o ∧ o.types.body = some t := by
  unfold loan
  cases os[i]? with
  | none => simp
  | some o => cases h : o.types.body <;> simp [h,eq_comm]

-- spec: ops.using.needs
def Permitted (os : List Selection) : Use → Prop
  | .place n a => ∀ b ∈ loans os, b.place = n → b.need.entry ≠ 2 ∧ a ≠ .transfer
  | .inside i a => Inside os i ∧ a ≠ .transfer

-- spec: ops.using.needs
def allows (os : List Selection) : Use → Bool
  | .place n a => (loans os).all fun b =>
    decide (b.place = n → b.need.entry ≠ 2 ∧ a ≠ .transfer)
  | .inside i a => (loan os i).isSome && decide (a ≠ .transfer)

-- spec: ops.using.needs
theorem allowed (os : List Selection) (u : Use) :
    allows os u = true ↔ Permitted os u := by
  cases u <;> simp only [allows,Permitted,List.all_eq_true,decide_eq_true_eq,
    Bool.and_eq_true,available]

-- spec: ops.using.needs
def check (os : List Selection) (us : List Use) : Except Unit (List Use) :=
  if us.all (allows os) then .ok us else .error ()

-- spec: ops.using.needs
def Valid (os : List Selection) (us vs : List Use) :=
  (∀ u ∈ us, Permitted os u) ∧ us = vs

-- spec: ops.using.needs
theorem checked (os : List Selection) (us vs : List Use) :
    check os us = .ok vs ↔ Valid os us vs := by
  simp only [check,guard_success,List.all_eq_true,allowed,Except.ok.injEq,Valid]

-- spec: ops.using.needs
def stage (os : List Selection) := Stage.ofDecision (check os) (Valid os) (checked os)

-- spec: ops.using.needs
theorem withheld (h : b ∈ loans os) (held : b.need.entry = 2)
    (m : Use.place b.place a ∈ us) : (stage os).check us = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩
  exact (ok _ m b h rfl).1 held

-- spec: ops.using.needs
theorem cannot_give (h : b ∈ loans os) (m : Use.place b.place .transfer ∈ us) :
    (stage os).check us = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩
  exact (ok _ m b h rfl).2 rfl

-- spec: ops.using.needs
theorem available_between (os : List Selection) (n : Nat) (k : Borrow) :
    (stage os).check [.place n (.lend k)] = .ok [.place n (.lend k)] ↔
      ∀ b ∈ loans os, b.place = n → b.need.entry ≠ 2 := by
  rw [Stage.accepts]
  constructor
  · intro h b m eq
    exact (h.1 _ List.mem_cons_self b m eq).1
  · intro h
    refine ⟨?_,rfl⟩
    intro u m
    obtain rfl := List.mem_singleton.mp m
    exact fun b mem eq => ⟨h b mem eq,by intro bad; cases bad⟩

-- spec: ops.using.needs
theorem body (os : List Selection) (i : Nat) (k : Borrow) :
    ((stage os).check [.inside i (.lend k)] = .ok [.inside i (.lend k)] ↔ Inside os i) ∧
    (stage os).check [.inside i .transfer] = .error () := by
  rw [Stage.accepts,Stage.errors]
  constructor
  · constructor
    · intro h; exact (h.1 _ List.mem_cons_self).1
    · intro h
      refine ⟨?_,rfl⟩
      intro u m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨h,by intro bad; cases bad⟩
  · rintro ⟨_,h⟩
    exact (h.1 _ List.mem_cons_self).2 rfl

end Reference.Validity.AuxRights
