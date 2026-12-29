import Reference.Validity.PermissionChoice

/-! Omitted permission lookup at a call or return after determining
the types. Each explicit operand already passed the ordinary place,
type and alias checks. The input supplies the access rights before
this call and the ordinary rule for conflict with a reserved place.
This includes any grouping-specific exceptions such as Merged. -/
namespace Reference.Validity.PermissionPlan
open PermissionType PermissionChoice

-- spec: fn.contract.find fn.contract.find.choice
inductive Mode where
  | read | write | take
  deriving DecidableEq

-- spec: fn.contract.find fn.contract.find.choice
structure Use where
  place : Nat
  mode : Mode

-- spec: fn.contract.find fn.contract.find.choice
structure Form where
  mode : Mode
  type : Request

-- spec: fn.contract.find fn.contract.find.choice
inductive Entry where
  | passed (u : Use)
  | omitted (q : Form)

-- spec: fn.contract.find fn.contract.find.choice
structure Context where
  definitions : Definitions
  recent : List Candidate
  available : Mode → Candidate → Bool
  compatible : Use → Use → Bool

-- spec: fn.contract.find fn.contract.find.choice
def explicit : Entry → Option Use
  | .passed u => some u
  | .omitted _ => none

-- spec: fn.contract.find fn.contract.find.choice
def reserved (xs : List Entry) := xs.filterMap explicit

-- spec: fn.contract.find fn.contract.find.choice
theorem reserved_iff (u : Use) (xs : List Entry) :
    u ∈ reserved xs ↔ Entry.passed u ∈ xs := by
  rw [reserved,List.mem_filterMap]
  constructor
  · rintro ⟨(_|_),m,e⟩ <;> cases e; exact m
  · exact fun h => ⟨_,h,rfl⟩

variable (c : Context)

-- spec: perm.find fn.contract.find fn.contract.find.choice
def scope (prior : List Use) (m : Mode) : Scope :=
  ⟨c.recent, fun x => c.available m x && prior.all (c.compatible ⟨x.place,m⟩)⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem eligible (prior : List Use) (q : Form) (x : Candidate) :
    Fits (scope c prior q.mode) (resolve c.definitions q.type) x ↔
      x.type = resolve c.definitions q.type ∧ c.available q.mode x = true ∧
        ∀ u ∈ prior, c.compatible ⟨x.place,q.mode⟩ u = true := by
  simp only [Fits,scope,Bool.and_eq_true,List.all_eq_true]

-- spec: perm.find fn.contract.find fn.contract.find.choice
def pick (prior : List Use) (q : Form) :=
  (PermissionChoice.pipeline c.definitions (scope c prior q.mode)).check q.type

-- spec: perm.find fn.contract.find fn.contract.find.choice
def Selected (prior : List Use) (q : Form) (x : Candidate) :=
  Chooses (scope c prior q.mode) (resolve c.definitions q.type) x

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem picked (prior : List Use) (q : Form) (x : Candidate) :
    pick c prior q = .ok x ↔ Selected c prior q x :=
  found ..

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem possible (prior : List Use) (q : Form) :
    (∃ x, pick c prior q = .ok x) ↔ ∃ x ∈ c.recent,
      x.type = resolve c.definitions q.type ∧ c.available q.mode x = true ∧
      ∀ u ∈ prior, c.compatible ⟨x.place,q.mode⟩ u = true := by
  rw [show pick c prior q =
    (PermissionChoice.pipeline c.definitions (scope c prior q.mode)).check q.type from rfl,needed]
  simp only [scope,Bool.and_eq_true,List.all_eq_true]

-- spec: fn.contract.find fn.contract.find.choice
def fill : List Use → List Entry → Except Unit (List Use)
  | _,[] => .ok []
  | prior,.passed u :: xs => (fill prior xs).map (u :: ·)
  | prior,.omitted q :: xs =>
    match pick c prior q with
    | .error _ => .error ()
    | .ok x =>
      let u : Use := ⟨x.place,q.mode⟩
      (fill (u :: prior) xs).map (u :: ·)

-- spec: fn.contract.find fn.contract.find.choice
inductive Fills : List Use → List Entry → List Use → Prop where
  | done : Fills prior [] []
  | written : Fills prior xs ys → Fills prior (.passed u :: xs) (u :: ys)
  | implicitArg : Selected c prior q x →
      Fills (⟨x.place,q.mode⟩ :: prior) xs ys →
      Fills prior (.omitted q :: xs) (⟨x.place,q.mode⟩ :: ys)

-- spec: fn.contract.find fn.contract.find.choice
theorem filled (prior : List Use) (xs : List Entry) (ys : List Use) :
    fill c prior xs = .ok ys ↔ Fills c prior xs ys := by
  constructor
  · induction xs generalizing prior ys with
    | nil => intro h; cases h; exact .done
    | cons x xs ih =>
      cases x with
      | passed u =>
        rw [fill]
        cases h : fill c prior xs with
        | error => intro e; cases e
        | ok us => intro e; cases e; exact .written ((ih _ _) h)
      | omitted q =>
        rw [fill]
        cases h : pick c prior q with
        | error => intro e; cases e
        | ok x =>
          dsimp only
          cases t : fill c (⟨x.place,q.mode⟩ :: prior) xs with
          | error => intro e; cases e
          | ok us => intro e; cases e; exact .implicitArg ((picked ..).mp h) ((ih _ _) t)
  · intro h
    induction h with
    | done => rfl
    | written _ ih => rw [fill,ih]; rfl
    | implicitArg sel _ ih => rw [fill,(picked ..).mpr sel]; dsimp only; rw [ih]; rfl

-- spec: fn.contract.find fn.contract.find.choice
def stage (prior : List Use) : Stage (List Entry) (List Use) Unit :=
  Stage.ofDecision (fun xs => fill c (reserved xs ++ prior) xs)
    (fun xs ys => Fills c (reserved xs ++ prior) xs ys)
    (fun xs => filled c (reserved xs ++ prior) xs)

-- spec: fn.contract.find fn.contract.find.choice
theorem no_retry (prior : List Use) (q : Form) (xs : List Entry)
    (first : Selected c prior q x)
    (failed : fill c (⟨x.place,q.mode⟩ :: prior) xs = .error ()) :
    fill c prior (.omitted q :: xs) = .error () := by
  rw [fill,(picked ..).mpr first]
  dsimp only
  rw [failed]; rfl

-- spec: fn.contract.find fn.contract.find.choice
theorem preserves_slots (h : Fills c prior xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

-- spec: fn.contract.find fn.contract.find.choice
theorem respects (h : Fills c prior xs ys) (n : Nat)
    (omitted : xs[n]? = some (.omitted q)) (used : ys[n]? = some u) :
    u.mode = q.mode ∧ ∀ v ∈ prior, c.compatible u v = true := by
  induction h generalizing n with
  | done => simp at omitted
  | written _ ih =>
    cases n with
    | zero => cases omitted
    | succ n => exact ih n omitted used
  | implicitArg sel _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Entry.omitted.injEq] at omitted used
      subst u
      subst q
      exact ⟨rfl,((eligible ..).mp (taken sel).2).2.2⟩
    | succ n =>
      obtain ⟨mode,ok⟩ := ih n omitted used
      exact ⟨mode,fun v hv => ok v (List.mem_cons_of_mem _ hv)⟩

-- spec: fn.contract.find fn.contract.find.choice
theorem explicit_first {before : List Use} (ok : (stage c before).check xs = .ok ys) (n : Nat)
    (omitted : xs[n]? = some (.omitted q)) (used : ys[n]? = some u) :
    ∀ v, Entry.passed v ∈ xs → c.compatible u v = true := by
  have legal : Fills c (reserved xs ++ before) xs ys := ((stage c before).accepts ..).mp ok
  exact fun v m => (respects _ legal n omitted used).2 v
    (List.mem_append_left _ ((reserved_iff ..).mpr m))

end Reference.Validity.PermissionPlan
