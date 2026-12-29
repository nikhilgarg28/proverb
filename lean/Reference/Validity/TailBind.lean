import Reference.Validity.TailBody
import Reference.Validity.TailColumns
import Reference.Validity.ContractColumns

/-! Supply public labels only after resolving the declaration. An
anonymous proof contributes evidence, never an additional owned
binding. A named proof and every other entry keep their positions. -/
namespace Reference.Validity.TailBind
open TailEntry TailBlock ContractList ContractColumns

-- spec: fn.contract.tail fn.contract.tail.branches
abbrev Names := Key → Option Nat

-- spec: fn.contract.tail fn.contract.tail.branches
def signature (names : Names) (xs : List Entry) : Signature Entry :=
  xs.map fun e => (.exposed (names e.key),e)

-- spec: fn.contract.tail fn.contract.tail.branches
abbrev Binding := Entry × Option Nat

-- spec: fn.contract.tail fn.contract.tail.branches
inductive Use where
  | localEntry (entry : Entry) (name : Option Nat)
  | fact (proposition : Ty)
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
def use (x : Binding) :=
  match x.1.key.1,x.2 with
  | .proof,none => Use.fact x.1.form.ty
  | _,_ => .localEntry x.1 x.2

-- spec: fn.contract.tail fn.contract.tail.branches
inductive UseOf : Binding → Use → Prop where
  | named : UseOf (e,some n) (.localEntry e (some n))
  | other : e.key.1 = .other → UseOf (e,none) (.localEntry e none)
  | anonymous : e.key.1 = .proof → UseOf (e,none) (.fact e.form.ty)

-- spec: fn.contract.tail fn.contract.tail.branches
theorem uses (x : Binding) (u : Use) : use x = u ↔ UseOf x u := by
  constructor
  · rintro rfl
    rcases x with ⟨e,_|n⟩
    · cases k : e.key.1 <;> simp only [use,k]
      · exact .anonymous k
      · exact .other k
    · unfold use; dsimp only
      cases e.key.1 <;> exact .named
  · intro h; cases h with
    | named => unfold use; dsimp only; split <;> first | rfl | contradiction
    | other k | anonymous k => simp only [use,k]

-- spec: fn.contract.tail fn.contract.tail.branches
theorem all_uses (xs : List Binding) (ys : List Use) :
    xs.map use = ys ↔ Each UseOf xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons ((uses ..).mp rfl) ih
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons,(uses ..).mpr h,ih]

-- spec: fn.contract.tail fn.contract.tail.branches
def deliver (names : Names) (args : Args Nat) (xs : List Entry) :=
  (ContractColumns.bind (signature names xs) .direct args).map (List.map use)

-- spec: fn.contract.tail fn.contract.tail.branches
def Delivered (names : Names) (args : Args Nat) (xs : List Entry) (ys : List Use) :=
  ∃ bs, Binds (signature names xs) args bs ∧ Each UseOf bs ys

-- spec: fn.contract.tail fn.contract.tail.branches fn.contract.explicit.named
theorem delivered (names : Names) (args : Args Nat) (xs : List Entry) (ys : List Use) :
    deliver names args xs = .ok ys ↔ Delivered names args xs ys := by
  change (List.map use <$> ContractColumns.bind (signature names xs) .direct args) = .ok ys ↔ _
  rw [map_ok]
  simp only [bound,all_uses,Delivered]

-- spec: fn.contract.tail fn.contract.tail.branches
def stage (names : Names) (args : Args Nat) : Stage (List Entry) (List Use) Unit :=
  Stage.ofDecision (deliver names args) (Delivered names args) (delivered names args)

-- spec: fn.contract.tail fn.contract.tail.branches fn.contract.explicit.named
theorem only_exported {names : Names} (h : Delivered names args xs ys) (m : Use.localEntry e n ∈ ys) :
    e ∈ xs := by
  obtain ⟨bs,bound,each⟩ := h
  rw [← (all_uses ..).mpr each,List.mem_map] at m
  obtain ⟨b,mem,eq⟩ := m
  have members := bound.1
  simp only [signature,List.map_map,Function.comp_def] at members
  change bs.map Prod.fst = xs.map id at members
  rw [List.map_id] at members
  have present : b.1 ∈ xs := members ▸ List.mem_map_of_mem mem
  cases (uses ..).mp eq <;> exact present

-- spec: fn.contract.tail fn.contract.tail.branches
theorem hidden {names : Names} (h : (e,Route.pass) ∉ rows) (ok : deliver names args (exports rows) = .ok ys) :
    Use.localEntry e n ∉ ys :=
  fun m => h ((exported ..).mp (only_exported ((delivered ..).mp ok) m))

-- spec: fn.contract.tail.branches
theorem missing {names : Names} (live : TailCompare.live arms = a :: bs)
    (join : TailJoin.merge outer arms = some p) (diff : ¬TailCompare.Agree outer a bs e.key.1)
    (ok : deliver names args p.output = .ok ys) : Use.localEntry e n ∉ ys :=
  fun m => diff (((TailColumns.retained a bs live p join e).mp
    (only_exported ((delivered ..).mp ok) m)).2)

end Reference.Validity.TailBind
