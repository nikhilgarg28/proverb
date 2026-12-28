import Reference.Validity.ClosureMethod

/-! Inputs are the distinct resolved associated requirements of a
method. A use in a mode identifies a slot independently of the type
written for it in a bound. An unneeded mode may have no slot. -/
namespace Reference.Validity.ClosureRoute
open PermissionPlan (Mode)
open PermissionType (Ty)
open UnitOperand (Need)
open BorrowSource (Align)

-- spec: fn.closure.needs.type
structure Slot where
  id : Nat
  mode : Mode
  fixed : Option Ty

-- spec: fn.closure.needs.type
structure Group where
  slot : Slot
  types : List Ty

-- spec: fn.closure.needs.type
def candidates (slots : List Slot) (m : Mode) :=
  slots.filter (fun s => decide (s.mode = m))

-- spec: fn.closure.needs.type
def Unique (slots : List Slot) (xs : List Need) :=
  ∀ q ∈ xs, ∃ s, candidates slots q.mode = [s]

-- spec: fn.closure.needs.type
def accepts (slots : List Slot) (xs : List Need) :=
  xs.all (fun q => decide ((candidates slots q.mode).length = 1))

-- spec: fn.closure.needs.type
theorem unambiguous (slots : List Slot) (xs : List Need) :
    accepts slots xs = true ↔ Unique slots xs := by
  simp only [accepts,Unique,List.all_eq_true,decide_eq_true_eq,List.length_eq_one_iff]

-- spec: fn.closure.needs.type
theorem destination (ok : Unique slots xs) (m : q ∈ xs) :
    ∃ s ∈ slots, s.mode = q.mode ∧ ∀ t ∈ slots, t.mode = q.mode → t = s := by
  obtain ⟨s,h⟩ := ok q m
  have all (t : Slot) : t = s ↔ t ∈ slots ∧ t.mode = q.mode := by
    rw [← List.mem_singleton,← h,candidates,List.mem_filter,decide_eq_true_eq]
  exact ⟨s,((all s).mp rfl).1,((all s).mp rfl).2,fun t u v => (all t).mpr ⟨u,v⟩⟩

-- spec: fn.closure.needs.type
inductive Collect (m : Mode) : List Need → List Ty → Prop where
  | nil : Collect m [] []
  | same : Collect m xs ts → Collect m (⟨t,m⟩ :: xs) (t :: ts)
  | other : n ≠ m → Collect m xs ts → Collect m (⟨t,n⟩ :: xs) ts

-- spec: fn.closure.needs.type
def select (m : Mode) (xs : List Need) :=
  (xs.filter (fun q => decide (q.mode = m))).map Need.type

-- spec: fn.closure.needs.type
theorem selected (m : Mode) (xs : List Need) (ts : List Ty) :
    select m xs = ts ↔ Collect m xs ts := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons n xs ih =>
      rcases n with ⟨t,k⟩
      by_cases e : k = m
      · subst k; simpa [select] using (Collect.same (t := t) ih)
      · simpa [select,e] using (Collect.other (t := t) e ih)
  · intro h; induction h with
    | nil => rfl
    | same _ ih => simp [select] at ih ⊢; exact ih
    | other ne _ ih => simpa [select,ne] using ih

-- spec: fn.closure.needs.type
def Groups (xs : List Need) (s : Slot) (g : Group) :=
  g.slot = s ∧ Collect s.mode xs g.types

-- spec: fn.closure.needs.type
def Valid (slots : List Slot) (xs : List Need) (out : List Group) :=
  Unique slots xs ∧ Align (Groups xs) slots out

-- spec: fn.closure.needs.type
def group (xs : List Need) (s : Slot) : Group := ⟨s,select s.mode xs⟩

-- spec: fn.closure.needs.type
theorem grouped (xs : List Need) (slots : List Slot) (out : List Group) :
    slots.map (group xs) = out ↔ Align (Groups xs) slots out := by
  constructor
  · rintro rfl; induction slots with
    | nil => exact .nil
    | cons s _ ih => exact .cons ⟨rfl,(selected ..).mp rfl⟩ ih
  · intro ok; induction ok with
    | nil => rfl
    | @cons s g _ _ one _ ih =>
      obtain ⟨rfl,ok⟩ := one
      rw [List.map_cons,ih,group,(selected ..).mpr ok]

-- spec: fn.closure.needs.type
def route (slots : List Slot) (xs : List Need) : Except Unit (List Group) :=
  if accepts slots xs then .ok (slots.map (group xs)) else .error ()

-- spec: fn.closure.needs.type
theorem routed (slots : List Slot) (xs : List Need) (out : List Group) :
    route slots xs = .ok out ↔ Valid slots xs out := by
  rw [route,Valid,← unambiguous,← grouped]; split <;> rename_i h <;> simp [h]

-- spec: fn.closure.needs.type
def stage (slots : List Slot) := Stage.ofDecision (route slots) (Valid slots) (routed slots)

-- spec: fn.closure.needs.type fn.closure.needs.method
theorem unmatched (h : ClosureOwn.Inherits ps es c) (q : Need)
    (own : ClosureOwn.Entry.permission q ∈ es) (i : Nat) (slots : List Slot)
    (xs : List ClosureMethod.Entry) :
    route slots (ClosureMethod.others c (⟨some i,q⟩ :: xs)) =
      route slots (ClosureMethod.others c xs) := by rw [(ClosureMethod.alias_of h own i xs).2]

-- spec: fn.closure.needs.type fn.closure.needs.method thread.start
theorem no_slots (c : ClosureOwn.Context) (xs : List ClosureMethod.Entry) :
    route [] (ClosureMethod.others c xs) = .ok [] ↔ ∀ e ∈ xs, e.need ∈ c.permissions := by
  rw [routed,Valid]
  constructor
  · intro h e m
    have known : c.permissions.any (ClosureMethod.matchesNeed e.need) = true ↔
        e.need ∈ c.permissions := by simp [List.any_eq_true,ClosureMethod.same]
    by_cases found : c.permissions.any (ClosureMethod.matchesNeed e.need) = true
    · exact known.mp found
    · have bad := mt known.mpr found
      have extra := (ClosureMethod.residual c xs e.need).mpr ⟨⟨e,m,rfl⟩,bad⟩
      obtain ⟨s,impossible⟩ := h.1 e.need extra
      cases impossible
  · intro h
    refine ⟨?_,.nil⟩
    intro q m
    obtain ⟨⟨e,inList,rfl⟩,bad⟩ := (ClosureMethod.residual c xs q).mp m
    exact (bad (h e inList)).elim

end Reference.Validity.ClosureRoute
