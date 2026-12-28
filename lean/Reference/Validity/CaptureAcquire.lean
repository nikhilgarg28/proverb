import Reference.Validity.CaptureParts
import Reference.Validity.CaptureScope

/-! The capture record preserves both dimensions of lookup. A
position identifies the unnamed field (including an empty one).
Every nonempty part records its actual source place and access. -/
namespace Reference.Validity.CaptureAcquire
open CaptureParts CaptureData
open CaptureSearch (World)
open UnitOperand (Need)
open BorrowSearch (Binding)

-- spec: fn.capture.by-type
structure Saved where
  entries : List Need
  providers : List Binding

-- spec: fn.capture.by-type fn.contract.find.choice
def acquire (w : World) (qs : List Need) : Except Unit Saved :=
  (select w qs).map (Saved.mk qs)

-- spec: fn.capture.by-type fn.contract.find.choice
def Valid (w : World) (qs : List Need) (s : Saved) :=
  s.entries = qs ∧ CaptureSolve.Valid w (moves qs) (block w 0 qs) s.providers

-- spec: fn.capture.by-type fn.contract.find.choice
theorem acquired (w : World) (qs : List Need) (s : Saved) :
    acquire w qs = .ok s ↔ Valid w qs s := by
  rcases s with ⟨es,bs⟩
  simp only [Valid,acquire,select,← CaptureSolve.solved]
  cases CaptureSolve.solve .. <;> simp [Except.map,eq_comm]

-- spec: fn.capture.by-type
def stage (w : World) := Stage.ofDecision (acquire w) (Valid w) (acquired w)

-- spec: fn.capture.by-type
def pipeline (e : ClosureEntries.Env) (w : World) :=
  (CaptureData.stage e).thenDo (stage w)

-- spec: fn.capture.by-type fn.contract.find.choice
theorem captured (e : ClosureEntries.Env) (w : World) (xs : List Input) (s : Saved) :
    (pipeline e w).check xs = .ok s ↔
      Each (Admits e) xs s.entries ∧ Valid w s.entries s := by
  rw [Stage.accepts]
  change (∃ qs, Each (Admits e) xs qs ∧ Valid w qs s) ↔ _
  constructor
  · rintro ⟨_,h,a⟩; rw [a.1]; exact ⟨h,a⟩
  · exact fun h => ⟨_,h⟩

-- spec: fn.capture.by-type perm.tuple.parts
theorem providers (ok : Valid w qs s) :
    s.providers.map Binding.need = block w 0 s.entries := by
  rw [ok.1]; exact CaptureSolve.ordered ok.2

-- spec: fn.capture.by-type perm.tuple.parts
def atIndex (i : Nat) (n : BorrowParts.Need) := decide (n.entry = i)

-- spec: fn.capture.by-type perm.tuple.parts
theorem skip {xs : List BorrowParts.Need} (h : ∀ n ∈ xs, ¬atIndex i n = true) :
    xs.filter (atIndex i) = [] := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    rw [List.forall_mem_cons] at h
    rw [List.filter_cons,ite_eq_right h.1,ih h.2]

-- spec: fn.capture.by-type perm.tuple.parts
theorem after (w : World) (qs : List Need) (i j : Nat) (lt : j < i) :
    (block w i qs).filter (atIndex j) = [] := by
  induction qs generalizing i with
  | nil => rfl
  | cons q qs ih =>
    rw [block,List.filter_append,ih _ (Nat.lt_succ_of_lt lt),List.append_nil]
    apply skip
    intro n m
    simp only [atIndex,position w i q m,decide_eq_true_eq]
    exact Nat.ne_of_gt lt

-- spec: fn.capture.by-type perm.tuple.parts
theorem selected (w : World) (qs : List Need) (i j : Nat) (atJ : qs[j]? = some q) :
    (block w i qs).filter (atIndex (i+j)) = parts w (i+j) q := by
  induction qs generalizing i j with
  | nil => cases atJ
  | cons x xs ih =>
    rw [block,List.filter_append]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atJ
      subst x
      rw [Nat.add_zero,after _ _ _ _ (Nat.lt_succ_self _),List.append_nil]
      exact List.filter_eq_self.mpr fun n m => decide_eq_true (position w i q m)
    | succ j =>
      have h : (parts w i x).filter (atIndex (i+j.succ)) = [] := by
        apply skip
        intro n m
        simp only [atIndex,position w i x m,decide_eq_true_eq]
        exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      rw [h,List.nil_append,Nat.add_succ,← Nat.succ_add]
      exact ih _ _ atJ

-- spec: fn.capture.by-type fn.capture.all
def sources (s : Saved) (i : Nat) := s.providers.filter fun b => atIndex i b.need

-- spec: fn.capture.by-type fn.capture.all perm.tuple.parts
theorem complete (ok : Valid w qs s) (atI : s.entries[i]? = some q) :
    (sources s i).map Binding.need = parts w i q := by
  have h := selected w s.entries 0 i atI
  rw [Nat.zero_add,← providers ok,List.filter_map] at h
  exact h

-- spec: fn.capture.by-type fn.capture.all
def contribution (home : Nat → CaptureScope.Local) (s : Saved) (i : Nat) :=
  CaptureScope.Import.typed ((sources s i).map fun b => home b.place) i

-- spec: fn.capture.by-type fn.capture.all
theorem contributes (home : Nat → CaptureScope.Local) (s : Saved) (i : Nat) :
    CaptureScope.Contributes (contribution home s i)
      ((sources s i).map fun b => home b.place) (.permission i) := .typed

-- spec: fn.capture.by-type perm.tuple.parts
theorem origin (w : World) (qs : List Need) (i : Nat) (m : n ∈ block w i qs) :
    ∃ j q, qs[j]? = some q ∧ n.entry = i+j := by
  induction qs generalizing i with
  | nil => cases m
  | cons q qs ih =>
    rcases List.mem_append.mp m with a | b
    · exact ⟨0,q,rfl,position w i q a⟩
    · obtain ⟨j,t,h,g⟩ := ih _ b
      exact ⟨j+1,t,h,by rw [g,Nat.succ_add,Nat.add_succ]⟩

-- spec: fn.capture.by-type fn.capture.all
theorem no_extra (ok : Valid w qs s) (m : b ∈ s.providers) :
    ∃ q, s.entries[b.need.entry]? = some q ∧ b ∈ sources s b.need.entry := by
  have p : b.need ∈ block w 0 s.entries := by
    rw [← providers ok]; exact List.mem_map_of_mem m
  obtain ⟨j,q,h,g⟩ := origin _ _ _ p
  rw [Nat.zero_add] at g
  refine ⟨q,by rw [g,h],List.mem_filter.mpr ⟨m,?_⟩⟩
  exact decide_eq_true rfl

end Reference.Validity.CaptureAcquire
