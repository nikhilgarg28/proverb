import Reference.Validity.RestGather

/-! The public signature sees only the result contents in declaration order. Parent requirements are interpreted separately on the complete final store. A frame is the cut of the borrowed inputs at one reachable yield, after earlier moves and replacements. -/
namespace Reference.Validity.RestLaw
open RestFrame

variable {V : Type}

-- spec: fn.accessor.restore core.check.accessor-def
def outputs (fs : List (Part V)) (xs : Store V) : List V :=
  (fs.zip xs).filterMap fun (p,x) => if p.role.isSome then some x.2 else none

-- spec: fn.accessor.restore core.check.accessor-def
theorem result_count {xs : Store V} (f : Fits fs xs) :
    (outputs fs xs).length = (fs.filterMap Part.role).length := by
  induction f with
  | nil => rfl
  | @fixed p _ _ _ _ ih | @write p _ _ _ _ _ ih =>
    unfold outputs at *
    cases e : p.role <;> simp [e,ih]

-- spec: fn.accessor.restore core.check.accessor-def
structure Parent (V : Type) where
  name : Nat
  typed : Store V → Prop
  permissions : Store V → Prop
  invariant : Store V → Prop

-- spec: fn.accessor.restore core.check.accessor-def
def Restored (p : Parent V) (xs : Store V) :=
  p.typed xs ∧ p.permissions xs ∧ p.invariant xs

-- spec: fn.accessor.restore core.check.accessor-def
abbrev Types (V : Type) := Stage (List V) Unit Unit

-- spec: fn.accessor.restore core.check.accessor-def
structure Cut (V : Type) where
  parts : List (Part V)
  parents : List (Parent V)

-- spec: fn.accessor.restore core.check.accessor-def
def Allowed (types : Types V) (c : Cut V) (xs : Store V) :=
  Fits c.parts xs ∧ types.valid (outputs c.parts xs) ()

-- spec: fn.accessor.restore core.check.accessor-def
def Safe (types : Types V) (c : Cut V) :=
  ∀ xs, Allowed types c xs → ∀ p ∈ c.parents, Restored p xs

-- spec: fn.accessor.restore core.check.accessor-def
def Body (types : Types V) (reachable : Cut V → Prop) :=
  ∀ c, reachable c → Safe types c

-- spec: fn.accessor.restore core.check.accessor-def
theorem violates (types : Types V) (reach : Cut V → Prop) (site : reach c)
    (mutation : Allowed types c xs) (member : p ∈ c.parents) (bad : ¬Restored p xs) :
    ¬ Body types reach := fun h => bad (h _ site _ mutation _ member)

-- spec: fn.accessor.restore core.check.accessor-def
theorem conjunction (t : Types V) (fs : List (Part V)) (as bs : List (Parent V)) :
    Safe t ⟨fs,as ++ bs⟩ ↔ Safe t ⟨fs,as⟩ ∧ Safe t ⟨fs,bs⟩ := by
  constructor
  · intro h
    exact ⟨fun _ a _ m => h _ a _ (List.mem_append_left _ m),
           fun _ a _ m => h _ a _ (List.mem_append_right _ m)⟩
  · rintro ⟨ha,hb⟩ xs h p m
    exact (List.mem_append.mp m).elim (ha _ h p) (hb _ h p)

-- spec: fn.accessor.restore core.check.accessor-def
theorem cases_covered (types : Types V) (a b : Cut V → Prop) :
    Body types (fun c => a c ∨ b c) ↔ Body types a ∧ Body types b :=
  ⟨fun h => ⟨fun c x => h c (.inl x),fun c y => h c (.inr y)⟩,
    fun h c x => x.elim (h.1 c) (h.2 c)⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem weaker (a b : Types V) (h : ∀ vs, a.valid vs () → b.valid vs ())
    (ok : Safe b c) : Safe a c :=
  fun xs k => ok xs ⟨k.1,h _ k.2⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem receipt (types : Types V) (c : Cut V)
    (typed : types.valid (outputs c.parts (initial c.parts)) ()) (ok : Safe types c) :
    ∀ p ∈ c.parents, Restored p (initial c.parts) :=
  ok _ ⟨unchanged _,typed⟩

end Reference.Validity.RestLaw
