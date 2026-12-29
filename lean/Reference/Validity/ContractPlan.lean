import Reference.Validity.ContractCall

/-! Instantiate ordinary discharge with the established lookup rule for
one-part entries. Written operands go through ordinary argument checking.
Other permission shapes may supply their own discharge stage. -/
namespace Reference.Validity.ContractPlan
open ContractFrame PermissionType PermissionPlan UnitOperand

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
abbrev Written := Stage (Need × Argument) Use Unit

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
abbrev Item := Need × Option Argument

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
def convert (written : Written) : Item → Except Unit Entry
  | (⟨.atom (.permission n),m⟩,none) => .ok (.omitted ⟨m,.atom (.rigid (.permission n))⟩)
  | (_,none) => .error ()
  | (q,some a) => (written.check (q,a)).map Entry.passed

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
inductive Converts (written : Written) : Item → Entry → Prop where
  | automatic : Converts written (⟨.atom (.permission n),m⟩,none)
      (.omitted ⟨m,.atom (.rigid (.permission n))⟩)
  | explicit : written.valid (q,a) u → Converts written (q,some a) (.passed u)

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
theorem converted (written : Written) (x : Item) (e : Entry) :
    convert written x = .ok e ↔ Converts written x e := by
  constructor
  · rcases x with ⟨⟨t,m⟩,_|a⟩
    · rcases t with (_|_)|_|⟨_,_⟩ <;> intro h <;> cases h
      exact .automatic
    · rw [convert]
      cases k : written.check _ <;> intro h <;> cases h
      exact .explicit ((written.accepts ..).mp k)
  · intro h
    cases h with
    | automatic => rfl
    | explicit h => rw [convert,(written.accepts ..).mpr h]; rfl

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
inductive Entries (written : Written) : List Item → List Entry → Prop where
  | done : Entries written [] []
  | next : Converts written x e → Entries written xs es → Entries written (x :: xs) (e :: es)

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
theorem entries (written : Written) (xs : List Item) (es : List Entry) :
    xs.mapM (convert written) = .ok es ↔ Entries written xs es := by
  constructor
  · induction xs generalizing es with
    | nil => intro h; cases h; exact .done
    | cons x xs ih =>
      rw [List.mapM_cons]
      cases h : convert written x with
      | error => intro e; cases e
      | ok v =>
        cases k : xs.mapM (convert written) <;> intro e <;> cases e
        exact .next ((converted ..).mp h) (ih _ k)
  · intro ok
    induction ok with
    | done => rfl
    | next h _ ih => rw [List.mapM_cons,(converted ..).mpr h,ih]; rfl

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge
structure Input where
  written : Written
  rights : Rights
  context : PermissionPlan.Context
  agrees : rights.compatible = context.compatible

variable (c : Input)

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge fn.contract.unit
def supply (d : Demands) : Except Unit (List Use) := do
  let es ← d.2.mapM (convert c.written)
  if free c.rights (reserved es ++ d.1) then (PermissionPlan.stage c.context d.1).check es
  else .error ()

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge fn.contract.unit
def Valid (d : Demands) (us : List Use) :=
  ∃ es, Entries c.written d.2 es ∧ Permitted c.rights (reserved es ++ d.1) ∧
    Fills c.context (reserved es ++ d.1) es us

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge fn.contract.unit
theorem supplied (d : Demands) (us : List Use) :
    supply c d = .ok us ↔ Valid c d us := by
  unfold supply Valid
  constructor
  · cases h : d.2.mapM (convert c.written) with
    | error => intro e; cases e
    | ok es =>
      simp only [bind,Except.bind]
      split
      · rename_i yes
        exact fun e => ⟨_,(entries ..).mp h,(permitted ..).mp yes,
          ((PermissionPlan.stage c.context d.1).accepts ..).mp e⟩
      · intro e; cases e
  · rintro ⟨es,h,p,f⟩
    rw [(entries ..).mpr h]
    simp only [bind,Except.bind,ite_eq_left ((permitted ..).mpr p)]
    exact ((PermissionPlan.stage c.context d.1).accepts ..).mpr f

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge fn.contract.unit
def stage : Stage Demands (List Use) Unit :=
  Stage.ofDecision (supply c) (Valid c) (supplied c)

-- spec: fn.contract.explicit.named fn.contract.find.choice fn.contract.discharge fn.contract.unit
theorem reserved_prior {i : Nat} (ok : Valid c d us)
    (pos : d.2[i]? = some (q,none)) (used : us[i]? = some u) (old : v ∈ d.1) :
    c.rights.compatible u v = true := by
  obtain ⟨es,types,p,chosen⟩ := ok
  have h : ∃ a, es[i]? = some (.omitted a) := by
    clear chosen used p
    generalize d.2 = xs at types pos
    induction types generalizing i with
    | done => simp at pos
    | next t _ ih =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
        cases pos
        cases t
        exact ⟨_,rfl⟩
      | succ j => exact ih pos
  obtain ⟨_,idx⟩ := h
  rw [c.agrees]
  exact (respects _ chosen i idx used).2 _ (List.mem_append_right _ old)

end Reference.Validity.ContractPlan
