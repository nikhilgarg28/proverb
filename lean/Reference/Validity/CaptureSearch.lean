import Reference.Validity.ModeInvocation
import Reference.Validity.Traversal

/-! Omitted operands for a mixed block. A read of a Copy value uses
read access. A move instead needs ownership and cannot fall back to
a borrowed side. Ordinary availability includes the caller's other
loans and explicit reservations. Place identities, types and rights
are those at the definition site. -/
namespace Reference.Validity.CaptureSearch
open BorrowParts BorrowSearch BorrowSequence BorrowSource MergedSide

-- spec: fn.capture.by-type fn.contract.find.choice
structure World where
  frame : Frame
  movable : PermissionChoice.Candidate → Bool
  copy : Nat → Bool

-- spec: fn.capture.by-type fn.contract.find.choice
def shelf (w : World) (move : Bool) : Shelf :=
  if move then ⟨w.frame.ordinary.recent, fun _ => w.movable⟩ else w.frame.ordinary

variable (w : World) (moves : Need → Bool)

-- spec: fn.capture.by-type fn.contract.find.choice
inductive Chooses : List Binding → List Need → List Slot → Prop where
  | nil : Chooses prior [] []
  | next : Pick (shelf w (moves n)) prior n (some p) →
      Chooses (⟨n,p⟩ :: prior) ns xs →
      Chooses prior (n :: ns) ((n,some p) :: xs)
  | defer : moves n = false → Pick w.frame.ordinary prior n none →
      Chooses prior ns xs → Chooses prior (n :: ns) ((n,none) :: xs)

-- spec: fn.capture.by-type fn.contract.find.choice
def choose : List Binding → List Need → Except Unit (List Slot)
  | _,[] => .ok []
  | prior,n :: ns =>
    match pick (shelf w (moves n)) prior n with
    | some p => (choose (⟨n,p⟩ :: prior) ns).map ((n,some p) :: ·)
    | none => if moves n then .error () else (choose prior ns).map ((n,none) :: ·)

-- spec: fn.capture.by-type fn.contract.find.choice
theorem chosen (prior : List Binding) (ns : List Need) (xs : List Slot) :
    choose w moves prior ns = .ok xs ↔ Chooses w moves prior ns xs := by
  constructor
  · induction ns generalizing prior xs with
    | nil => intro h; cases h; exact .nil
    | cons n ns ih =>
      rw [choose]
      cases h : pick (shelf w (moves n)) prior n with
      | some p =>
        simp only
        cases g : choose w moves (⟨n,p⟩ :: prior) ns <;> intro r <;> cases r
        exact .next ((picked ..).mp h) (ih _ _ g)
      | none =>
        cases e : moves n with
        | true => intro r; cases r
        | false =>
          rw [e] at h
          cases g : choose w moves prior ns <;> intro r <;> cases r
          exact .defer e ((picked ..).mp h) (ih _ _ g)
  · intro h
    induction h with
    | nil => rfl
    | next p _ ih => simp only [choose,(picked ..).mpr p,ih,Except.map]
    | defer no p _ ih =>
      rw [choose,no,show shelf w false = w.frame.ordinary from rfl,(picked ..).mpr p,ih]
      rfl

-- spec: fn.capture.by-type fn.contract.find.choice
def stage := Stage.ofDecision (choose w moves []) (Chooses w moves []) (chosen w moves [])

-- spec: fn.capture.by-type fn.contract.find.choice
theorem ordered (h : Chooses w moves prior ns xs) : xs.map Prod.fst = ns := by
  induction h with
  | nil => rfl
  | next _ _ ih | defer _ _ _ ih => rw [List.map_cons,ih]

-- spec: fn.capture.by-type fn.contract.find.choice
theorem ordinary (prior : List Binding) (ns : List Need) (xs : List Slot) :
    Chooses w (fun _ => false) prior ns xs ↔ Scans w.frame.ordinary prior ns xs := by
  constructor
  · intro h
    induction h with
    | nil => exact .empty
    | next p _ ih => exact .found p ih
    | defer _ p _ ih => exact .later p ih
  · intro h
    induction h with
    | empty => exact .nil
    | found p _ ih => exact .next p ih
    | later p _ ih => exact .defer rfl p ih

-- spec: fn.capture.by-type fn.contract.find.choice
theorem no_move (n : Need) (ns : List Need) (prior : List Binding) (mv : moves n = true)
    (bad : ∀ x ∈ w.frame.ordinary.recent, ¬ FitsPart (shelf w true) prior n x) :
    choose w moves prior (n :: ns) = .error () := by
  rw [choose,mv,(missing (shelf w true) prior n).mpr bad]; rfl

end Reference.Validity.CaptureSearch
