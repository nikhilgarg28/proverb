import Reference.Validity.Stage

/-! Align a list after # with a resolved public declaration. Labels are
unique on that declaration. Keep one position per entry, including fixed
register and flag requirements that a caller cannot supply. -/
namespace Reference.Validity.ContractList
variable {A : Type}

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
inductive Label where
  | fixed
  | exposed (name : Option Nat)
  deriving DecidableEq

-- spec: fn.contract.explicit.named fn.contract.explicit
inductive Args (A : Type) where
  | positional (args : List A)
  | named (args : List (Nat × A))

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs fn.contract.unit
def positional : List Label → List A → Except Unit (List (Option A))
  | [],[] => .ok []
  | .fixed :: ls,xs => (positional ls xs).map (none :: ·)
  | .exposed _ :: ls,x :: xs => (positional ls xs).map (some x :: ·)
  | _,_ => .error ()

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs fn.contract.unit
inductive Positions : List Label → List A → List (Option A) → Prop where
  | nil : Positions [] [] []
  | skip : Positions ls xs ys → Positions (.fixed :: ls) xs (none :: ys)
  | give : Positions ls xs ys → Positions (.exposed n :: ls) (x :: xs) (some x :: ys)

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs fn.contract.unit
theorem positioned (ls : List Label) (xs : List A) (ys : List (Option A)) :
    positional ls xs = .ok ys ↔ Positions ls xs ys := by
  constructor
  · induction ls generalizing xs ys with
    | nil => cases xs <;> intro eq <;> cases eq; exact .nil
    | cons l ls ih =>
      cases l with
      | fixed =>
        rw [positional]
        cases e : positional ls xs <;> intro h <;> cases h
        exact .skip (ih _ _ e)
      | exposed n =>
        cases xs with
        | nil => intro e; cases e
        | cons x xs =>
          rw [positional]
          cases e : positional ls xs <;> intro h <;> cases h
          exact .give (ih _ _ e)
  · intro h
    induction h with
    | nil => rfl
    | skip _ ih | give _ ih => rw [positional,ih]; rfl

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs fn.contract.unit
theorem in_order (h : Positions ls xs ys) :
    ys.length = ls.length ∧ ys.filterMap id = xs := by
  induction h <;> simp_all

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs fn.contract.unit
theorem arity (ls : List Label) (xs : List A) :
    (∃ ys, Positions ls xs ys) ↔ (ls.filter (· != .fixed)).length = xs.length := by
  induction ls generalizing xs with
  | nil =>
    cases xs with
    | nil => exact iff_of_true ⟨_,.nil⟩ rfl
    | cons => exact iff_of_false (by rintro ⟨_,h⟩; cases h) (Ne.symm (Nat.succ_ne_zero _))
  | cons l ls ih =>
    cases l with
    | fixed =>
      rw [show ((Label.fixed :: ls).filter (· != .fixed)) = ls.filter (· != .fixed) by rfl,← ih]
      exact ⟨by rintro ⟨_,h⟩; cases h; exact ⟨_,by assumption⟩,
        fun ⟨_,h⟩ => ⟨_,.skip h⟩⟩
    | exposed n =>
      cases xs with
      | nil =>
        exact iff_of_false (by rintro ⟨_,h⟩; cases h) (Nat.succ_ne_zero _)
      | cons x xs =>
        change _ ↔ (ls.filter (· != .fixed)).length + 1 = xs.length + 1
        rw [Nat.succ.injEq,← ih]
        exact ⟨by rintro ⟨_,h⟩; cases h; exact ⟨_,by assumption⟩,
          fun ⟨_,h⟩ => ⟨_,.give h⟩⟩

-- spec: fn.contract.explicit.named fn.contract.explicit
def read (k : Nat) : List (Nat × A) → Option A
  | [] => none
  | (j,x) :: rest => if k = j then some x else read k rest

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem read_iff (xs : List (Nat × A)) (unique : (xs.map Prod.fst).Nodup) :
    read k xs = some v ↔ (k,v) ∈ xs := by
  induction xs with
  | nil => simp [read]
  | cons a xs ih =>
    rcases a with ⟨j,y⟩
    simp only [List.map_cons,List.nodup_cons] at unique
    by_cases e : k = j
    · subst j
      have missing : (k,v) ∉ xs := fun h => unique.1 (List.mem_map_of_mem (f := Prod.fst) h)
      simp [read,missing,eq_comm]
    · simp [read,e,ih unique.2]

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
def atLabel (xs : List (Nat × A)) : Label → Option A
  | .exposed (some k) => read k xs
  | _ => none

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
def Legal (ls : List Label) (xs : List (Nat × A)) :=
  (xs.map Prod.fst).Nodup ∧ ∀ p ∈ xs, Label.exposed (some p.1) ∈ ls

-- spec: fn.contract.explicit.named fn.contract.explicit
def align (ls : List Label) : Args A → Except Unit (List (Option A))
  | .positional xs => positional ls xs
  | .named xs =>
    if (xs.map Prod.fst).Nodup && xs.all (fun p => ls.contains (.exposed (some p.1))) then
      .ok (ls.map (atLabel xs))
    else .error ()

-- spec: fn.contract.explicit.named fn.contract.explicit
def Aligned (ls : List Label) : Args A → List (Option A) → Prop
  | .positional xs,ys => Positions ls xs ys
  | .named xs,ys => Legal ls xs ∧ ys = ls.map (atLabel xs)

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem aligned (ls : List Label) (args : Args A) (ys : List (Option A)) :
    align ls args = .ok ys ↔ Aligned ls args ys := by
  cases args with
  | positional => exact positioned ..
  | named xs =>
    simp only [align,Aligned,Legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.contains_iff_mem]
    split
    · rename_i h
      exact ⟨by intro e; cases e; exact ⟨h,rfl⟩,by rintro ⟨_,rfl⟩; rfl⟩
    · rename_i no
      exact iff_of_false (by intro e; cases e) (fun h => no h.1)

-- spec: fn.contract.explicit.named fn.contract.explicit
def stage (ls : List Label) : Stage (Args A) (List (Option A)) Unit :=
  Stage.ofDecision (align ls) (Aligned ls) (aligned ls)

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
theorem length (ok : Aligned ls (args : Args A) ys) : ys.length = ls.length := by
  cases args with
  | positional => exact (in_order ok).1
  | named => simp [show ys = _ from ok.2]

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem names {i : Nat} {xs : List (Nat × A)} (ok : Aligned ls (.named xs) ys) (slot : ls[i]? = some (.exposed (some k))) :
    ys[i]? = some (some v) ↔ (k,v) ∈ xs := by
  rw [ok.2,List.getElem?_map,slot]
  exact ⟨fun h => (read_iff xs ok.1.1).mp (Option.some.inj h),
    fun h => congrArg some ((read_iff xs ok.1.1).mpr h)⟩

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
theorem skipped {i : Nat} (ok : Aligned ls (args : Args A) ys) (slot : ls[i]? = some .fixed) :
    ys[i]? = some none := by
  cases args with
  | named => rw [ok.2,List.getElem?_map,slot]; rfl
  | positional =>
    unfold Aligned at ok
    induction ok generalizing i with
    | nil => simp at slot
    | skip _ ih => cases i with
      | zero => rfl
      | succ n => exact ih slot
    | give _ ih => cases i with
      | zero => cases slot
      | succ n => exact ih slot

end Reference.Validity.ContractList
