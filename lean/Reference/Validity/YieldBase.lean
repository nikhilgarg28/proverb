import Reference.Validity.SepSafety

/-! Origins of resolved places. The distinction between a static
handle's referent and the local holding the handle is essential.
The permission case describes storage reached via a borrowed
permission, not an arbitrary local authorized by a proof. -/
namespace Reference.Validity.YieldBase
open PermissionPlan (Mode)

-- spec: fn.accessor.origin core.check.accessor-def
inductive Loan where
  | shared | exclusive
  deriving DecidableEq

-- spec: fn.accessor.origin core.check.accessor-def
def mode : Loan → Mode
  | .shared => .read
  | .exclusive => .write

-- spec: fn.accessor.origin core.check.accessor-def
def Provides (held requested : Loan) :=
  requested = .shared ∨ held = .exclusive

-- spec: fn.accessor.origin core.check.accessor-def
def can (held requested : Loan) : Bool :=
  decide (requested = .shared ∨ held = .exclusive)

-- spec: fn.accessor.origin core.check.accessor-def
theorem permission (a b : Loan) : can a b = true ↔ Provides a b := by
  simp [can,Provides]

-- spec: fn.accessor.origin core.check.accessor-def
inductive Permanent where
  | constant | static | string | bytes | referent

-- spec: fn.accessor.origin core.check.accessor-def
inductive Permission where
  | needs | parameter | owned

-- spec: fn.accessor.origin core.check.accessor-def
inductive Root where
  | parameter (name : Nat) (held : Mode)
  | storage (key : Nat) (via : Permission) (held : Mode)
  | permanent (kind : Permanent) (block : Nat)
  | local (name : Nat)

-- spec: fn.accessor.origin core.check.accessor-def
inductive Supports : Root → Loan → Prop where
  | parameter : Provides m r → Supports (.parameter i (mode m)) r
  | needs : Provides m r → Supports (.storage i .needs (mode m)) r
  | borrowed : Provides m r → Supports (.storage i .parameter (mode m)) r
  | permanent : Supports (.permanent kind i) .shared

-- spec: fn.accessor.origin core.check.accessor-def
def borrow : Mode → Option Loan
  | .read => some .shared
  | .write => some .exclusive
  | .take => none

-- spec: fn.accessor.origin core.check.accessor-def
def base : Root → Option Loan
  | .parameter _ m | .storage _ .needs m | .storage _ .parameter m => borrow m
  | .permanent .. => some .shared
  | .local _ | .storage _ .owned _ => none

-- spec: fn.accessor.origin core.check.accessor-def
theorem borrowed (m : Mode) (a : Loan) : borrow m = some a ↔ m = mode a := by
  cases m <;> cases a <;> simp [borrow,mode]

-- spec: fn.accessor.origin core.check.accessor-def
theorem supports (x : Root) (m : Loan) :
    (∃ a, base x = some a ∧ Provides a m) ↔ Supports x m := by
  constructor
  · rintro ⟨a,h,ok⟩
    cases x with
    | «local» => cases h
    | permanent =>
      cases h
      rcases ok with rfl|bad
      · exact .permanent
      · cases bad
    | parameter i k =>
      rw [(borrowed k a).mp h]
      exact .parameter ok
    | storage i p k =>
      cases p with
      | owned => cases h
      | needs => rw [(borrowed k a).mp h]; exact .needs ok
      | parameter => rw [(borrowed k a).mp h]; exact .borrowed ok
  · intro h
    cases h with
    | permanent => exact ⟨.shared,rfl,.inl rfl⟩
    | parameter ok | needs ok | borrowed ok => exact ⟨_,(borrowed ..).mpr rfl,ok⟩

-- spec: fn.accessor.origin core.check.accessor-def
theorem exclusive (h : Supports x .exclusive) : base x = some .exclusive := by
  obtain ⟨_,a,b⟩ := (supports ..).mpr h
  rcases b with bad | rfl
  · cases bad
  · exact a

end Reference.Validity.YieldBase
