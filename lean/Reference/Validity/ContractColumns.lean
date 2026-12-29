import Reference.Validity.ContractList

/-! The caller sees the selected declaration's labels. An implementation
can have different local binder names for those same positions. -/
namespace Reference.Validity.ContractColumns
open ContractList
variable {A B E O : Type}

-- spec: fn.contract.explicit.named fn.contract.explicit
abbrev Signature (A : Type) := List (Label × A)

-- spec: fn.contract.explicit.named fn.contract.explicit
inductive Dispatch where
  | direct
  | member (implementationBinders : List (Option Nat))

-- spec: fn.contract.explicit.named fn.contract.explicit
def visible (decl : Signature A) : Dispatch → List Label
  | .direct => decl.map Prod.fst
  | .member _ => decl.map Prod.fst

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
def bind (decl : Signature A) (target : Dispatch) (args : Args B) :=
  (align (visible decl target) args).map (fun xs => (decl.map Prod.snd).zip xs)

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
def Binds (decl : Signature A) (args : Args B) (out : List (A × Option B)) :=
  out.map Prod.fst = decl.map Prod.snd ∧ Aligned (decl.map Prod.fst) args (out.map Prod.snd)

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
theorem bound (decl : Signature A) (target : Dispatch) (args : Args B)
    (out : List (A × Option B)) :
    bind decl target args = .ok out ↔ Binds decl args out := by
  rw [bind,show visible decl target = decl.map Prod.fst by cases target <;> rfl]
  constructor
  · cases h : align (decl.map Prod.fst) args with
    | error => intro e; cases e
    | ok xs =>
      intro eq; cases eq
      have ok := (aligned ..).mp h
      have size : (decl.map Prod.snd).length = xs.length := by
        rw [ContractList.length ok,List.length_map,List.length_map]
      exact ⟨List.map_fst_zip (Nat.le_of_eq size),by dsimp only; rw [List.map_snd_zip (Nat.le_of_eq size.symm)]; exact ok⟩
  · rintro ⟨a,b⟩
    rw [(aligned ..).mpr b]
    exact congrArg Except.ok (List.zip_of_prod a rfl).symm

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
def stage (decl : Signature A) (target : Dispatch) :
    Stage (Args B) (List (A × Option B)) Unit :=
  Stage.ofDecision (bind decl target) (Binds decl) (bound decl target)

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem public_names (decl : Signature A) (args : Args B) (ns : List (Option Nat)) :
    bind decl (.member ns) args = bind decl .direct args := rfl

-- spec: fn.contract.explicit.named fn.contract.explicit asm.instr.needs
theorem hidden {i : Nat} (ok : Binds decl (args : Args B) (out : List (A × Option B)))
    (entry : decl[i]? = some (.fixed,t)) :
    out[i]? = some (t,none) := by
  have a := congrArg (fun xs : List A => xs[i]?) ok.1
  have b := ContractList.skipped (i := i) ok.2 (by rw [List.getElem?_map,entry]; rfl)
  simp only [List.getElem?_map,entry] at a b
  cases h : out[i]? with
  | none => rw [h] at b; cases b
  | some pair =>
    cases pair
    rw [h] at a b
    simp only [Option.map_some,Option.some.injEq] at a b
    simp [a,b]

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem at_name {i : Nat} (ok : Binds decl (.named xs) (out : List (A × Option B)))
    (entry : decl[i]? = some (.exposed (some k),t)) :
    out[i]? = some (t,some v) ↔ (k,v) ∈ xs := by
  have a := congrArg (fun ts : List A => ts[i]?) ok.1
  have b := ContractList.names (i := i) (v := v) (k := k) ok.2
    (by rw [List.getElem?_map,entry]; rfl)
  rw [← b,List.getElem?_map]
  simp only [List.getElem?_map,entry] at a
  cases h : out[i]? with
  | none => simp
  | some pair =>
    rw [h] at a
    simp only [Option.map_some,Option.some.injEq] at a
    cases pair
    simp_all

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
def pipeline (decl : Signature A) (target : Dispatch)
    (next : Stage (List (A × Option B)) O E) : Stage (Args B) O (Sum Unit E) :=
  (stage decl target).thenDo next

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.unit
theorem applied (decl : Signature A) (target : Dispatch) (args : Args B)
    (next : Stage (List (A × Option B)) O E) (o : O) :
    (pipeline decl target next).check args = .ok o ↔
      ∃ xs, Binds decl args xs ∧ next.valid xs o :=
  (pipeline decl target next).accepts ..

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem dispatch_independent (decl : Signature A) (target : Dispatch)
    (next : Stage (List (A × Option B)) O E) (args : Args B) :
    (pipeline decl target next).check args = (pipeline decl .direct next).check args := by
  cases target <;> rfl

end Reference.Validity.ContractColumns
