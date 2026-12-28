import Reference.Validity.CaptureInside

/-! Project a closure lifetime onto its captured place identities.
Outer accesses include arguments evaluated after the literal, loans
of the receiving function, and work between invocations. For an
invocation the ordinary call supplies its own resolved footprint
(including declared needs). Capture lookup never runs at a call.
Changes to the contents of a place do not change its identity. -/
namespace Reference.Validity.CaptureLive
open CaptureAcquire CaptureRights
open UnitOperand (Borrow)
open MergedPlace (Path)

-- spec: fn.capture.by-type
abbrev Access := Borrow × Path

-- spec: fn.capture.by-type
inductive Event where
  | outside (a : Access)
  | invoke (uses : List Access)
  | store

variable (paths : Paths)

-- spec: fn.capture.by-type
def Safe (s : Saved) (a : Access) :=
  ∀ b ∈ s.providers, Allows true a.1 a.2 (paths b.place) (effect s b)

-- spec: fn.capture.by-type
inductive Permits (s : Saved) : Event → Prop where
  | outside : Safe paths s a → Permits s (.outside a)
  | invoke : (∀ a ∈ xs, Safe paths s a) → Permits s (.invoke xs)
  | store : (∀ q ∈ s.entries, q.mode = .take) → Permits s .store

-- spec: fn.capture.by-type
def step (s : Saved) : Event → Except Unit Saved
  | .outside a => if free paths s true a.1 a.2 then .ok s else .error ()
  | .invoke xs => if xs.all (fun a => free paths s true a.1 a.2) then .ok s else .error ()
  | .store => CaptureInside.stored s

-- spec: fn.capture.by-type
theorem stepped (s : Saved) (x : Event) (t : Saved) :
    step paths s x = .ok t ↔ Permits paths s x ∧ s = t := by
  cases x <;> simp only [step,guard_success,List.all_eq_true,clear,
    Except.ok.injEq,CaptureInside.storable]
  all_goals
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨by constructor; exact a,rfl⟩
    · rintro ⟨a,rfl⟩; cases a; exact ⟨by assumption,rfl⟩

-- spec: fn.capture.by-type
def run (s : Saved) : List Event → Except Unit Saved
  | [] => .ok s
  | x :: xs => do
    let t ← step paths s x
    run t xs

-- spec: fn.capture.by-type
theorem executed (s : Saved) (xs : List Event) (t : Saved) :
    run paths s xs = .ok t ↔ (∀ x ∈ xs, Permits paths s x) ∧ s = t := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run,bind_ok,stepped,ih,List.forall_mem_cons]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,g,rfl⟩; exact ⟨⟨h,g⟩,rfl⟩
    · rintro ⟨⟨h,g⟩,rfl⟩; exact ⟨_,⟨h,rfl⟩,g,rfl⟩

-- spec: fn.capture.by-type
def stage (xs : List Event) := Stage.ofDecision (fun s => run paths s xs)
  (fun s t => (∀ x ∈ xs, Permits paths s x) ∧ s = t) (fun s => executed paths s xs)

-- spec: fn.capture.by-type fn.contract.find.choice
def pipeline (e : ClosureEntries.Env) (w : CaptureSearch.World) (xs : List Event) :=
  (CaptureAcquire.pipeline e w).thenDo (stage paths xs)

-- spec: fn.capture.by-type fn.contract.find.choice
theorem through (e : ClosureEntries.Env) (w : CaptureSearch.World) (xs : List Event)
    (input : List CaptureData.Input) (s : Saved) :
    (pipeline paths e w xs).check input = .ok s ↔
      (CaptureAcquire.pipeline e w).check input = .ok s ∧
        ∀ x ∈ xs, Permits paths s x := by
  rw [Stage.accepts,Stage.accepts]
  change (∃ t, (CaptureAcquire.pipeline e w).valid input t ∧
    (∀ x ∈ xs, Permits paths t x) ∧ t = s) ↔ _
  constructor
  · rintro ⟨_,h,g,rfl⟩; exact ⟨h,g⟩
  · exact fun h => ⟨_,h.1,h.2,rfl⟩

-- spec: fn.capture.by-type
theorem repeated (s : Saved) (n : Nat) :
    run paths s (List.replicate n (.invoke [])) = .ok s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,run,step]; exact ih

-- spec: fn.capture.by-type
theorem throughout (ok : run paths s (pre ++ x :: post) = .ok t)
    (atSite : x = .outside a ∨ ∃ xs, x = .invoke xs ∧ a ∈ xs)
    (m : b ∈ s.providers) (loan : effect s b = .held h)
    (over : ¬MergedPlace.DisjointPaths a.2 (paths b.place)) :
    s = t ∧ a.1 = .shared ∧ h = .shared := by
  obtain ⟨all,eq⟩ := (executed ..).mp ok
  have p := all x (List.mem_append_right _ List.mem_cons_self)
  have safe : Safe paths s a := by
    rcases atSite with rfl | ⟨ys,rfl,mem⟩
    · cases p; assumption
    · cases p with | invoke permitted => exact permitted a mem
  exact ⟨eq,held m loan ((clear ..).mpr safe) over⟩

-- spec: fn.capture.by-type
theorem any_order (s t : Saved) (perm : xs.Perm ys) :
    run paths s xs = .ok t ↔ run paths s ys = .ok t := by
  simp only [executed,perm.mem_iff]

end Reference.Validity.CaptureLive
