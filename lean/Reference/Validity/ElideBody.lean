import Reference.Validity.ElideSlots
import Reference.Validity.CoreDrop

/-! Effects of a resolved body, including all alternatives and implicit operations. Supplied drops are expanded with their constituent actions. Pure operations include logical proofs already checked for totality. Calls name resolved targets. Member calls record the declaration's mark separately from the implementation's mark. -/
namespace Reference.Validity.ElideBody
open ElideSlots

-- spec: fn.erase
inductive Dispatch where
  | direct
  | member (declared : Bool)

-- spec: fn.erase
inductive Action where
  | pureOp | loop | abort | enter | accessStatic
  | assembly (instruction : Nat)
  | drop (route : CoreDrop.Route)
  | call (via : Dispatch) (target : Nat)

-- spec: fn.erase
inductive Body where
  | trusted
  | code (steps : List Action)

-- spec: fn.erase
structure Decl where
  name : Nat
  marked : Bool
  signature : Header
  body : Body

-- spec: fn.erase
abbrev Program := List Decl

-- spec: fn.erase
def Marked (ds : Program) (n : Nat) :=
  ∃ d ∈ ds, d.name = n ∧ d.marked = true

-- spec: fn.erase
def marked (ds : Program) (n : Nat) :=
  ds.any fun d => decide (d.name = n) && d.marked

-- spec: fn.erase
theorem found (ds : Program) (n : Nat) : marked ds n = true ↔ Marked ds n := by
  simp [marked,Marked,List.any_eq_true]

-- spec: fn.erase
def permits : Dispatch → Bool
  | .direct => true
  | .member b => b

-- spec: fn.erase values.drop.contract
inductive Quiet (ds : Program) : Action → Prop where
  | pureOp : Quiet ds .pureOp
  | fields : Quiet ds (.drop (.supplied c))
  | direct : Marked ds n → Quiet ds (.call .direct n)
  | member : Marked ds n → Quiet ds (.call (.member true) n)

-- spec: fn.erase values.drop.contract
def quiet (ds : Program) : Action → Bool
  | .pureOp | .drop (.supplied _) => true
  | .call via n => permits via && marked ds n
  | _ => false

-- spec: fn.erase values.drop.contract
theorem permitted (ds : Program) (a : Action) : quiet ds a = true ↔ Quiet ds a := by
  constructor
  · cases a with
    | call via n =>
      cases via with
      | direct => exact fun h => .direct ((found ..).mp h)
      | member b =>
        cases b
        · intro h; cases h
        · exact fun h => .member ((found ..).mp h)
    | drop route => cases route <;> intro h <;> first | constructor | cases h
    | _ => intro h <;> first | constructor | cases h
  · intro h
    cases h with
    | direct h | member h => exact (found ..).mpr h
    | _ => rfl

-- spec: fn.erase values.drop.contract
theorem destructor (ds : Program) (h : CoreDrop.Selects src r) :
    Quiet ds (.drop r) ↔ ∃ c, src = .concrete .derived (some c) := by
  cases h <;> constructor <;> intro h <;>
    first | exact .fields | exact ⟨_,rfl⟩ | cases h | skip
  all_goals cases ‹_ = _›

-- spec: fn.erase
theorem dispatch (ds : Program) (via : Dispatch) (n : Nat) :
    Quiet ds (.call via n) ↔ permits via = true ∧ Marked ds n := by
  simp [← permitted,quiet,found]

variable (allow : Nat → Bool) (ds : Program)

-- spec: fn.erase
def Approved (d : Decl) :=
  d.marked = true → Invisible d.signature ∧
    match d.body with
    | .trusted => allow d.name = true
    | .code xs => ∀ a ∈ xs, Quiet ds a

-- spec: fn.erase
def approve (d : Decl) :=
  if d.marked then
    eligible d.signature && match d.body with
      | .trusted => allow d.name
      | .code xs => xs.all (quiet ds)
  else true

-- spec: fn.erase
theorem approved (d : Decl) : approve allow ds d = true ↔ Approved allow ds d := by
  rcases d with ⟨n,_|_,sig,_|xs⟩ <;>
    simp [approve,Approved,signature,List.all_eq_true,permitted]

-- spec: fn.erase
def calls : Action → Option Nat
  | .call _ n => some n
  | _ => none

-- spec: fn.erase
def targets (d : Decl) : List Nat :=
  match d.marked, d.body with
  | true, .code xs => xs.filterMap calls
  | _, _ => []

-- spec: fn.erase
def Calls (d : Decl) (n : Nat) :=
  d.marked = true ∧ ∃ xs via, d.body = .code xs ∧ Action.call via n ∈ xs

-- spec: fn.erase
theorem targets_iff (d : Decl) (n : Nat) : n ∈ targets d ↔ Calls d n := by
  rcases d with ⟨i,_|_,sig,_|xs⟩ <;> simp [targets,Calls,List.mem_filterMap]
  constructor
  · rintro ⟨a,m,h⟩
    cases a <;> cases h
    exact ⟨_,m⟩
  · rintro ⟨v,m⟩
    exact ⟨_,m,rfl⟩

-- spec: fn.erase
theorem closed (d : Decl) (n : Nat) (ok : Approved allow ds d) (edge : Calls d n) :
    Marked ds n := by
  obtain ⟨m,xs,v,b,a⟩ := edge
  have h := (ok m).2
  rw [b] at h
  exact ((dispatch ..).mp (h _ a)).2

end Reference.Validity.ElideBody
