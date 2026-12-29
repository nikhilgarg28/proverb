import Reference.Validity.RestLaw

/-! One static release request for one invocation. Children are the outstanding direct dependencies, including loans through individual components. The certificate belongs to the definition, never to the caller. -/
namespace Reference.Validity.RestRelease
open RestFrame RestLaw
variable {V : Type}

-- spec: fn.accessor.restore core.check.release
inductive Target where
  | parent | component (i : Nat)
  deriving DecidableEq

-- spec: fn.accessor.restore core.check.release
structure Request (V : Type) where
  target : Target
  children : List Nat
  endings : Endings V

-- spec: fn.accessor.restore core.check.release
def Ready (s : Request V) (es : Endings V) :=
  s.target = .parent ∧ s.children = [] ∧ s.endings = es

-- spec: fn.accessor.restore core.check.release
def beginAt (s : Request V) : Except Unit (Endings V) :=
  if s.target = .parent ∧ s.children = [] then .ok s.endings else .error ()

-- spec: fn.accessor.restore core.check.release
theorem begun (s : Request V) (es : Endings V) : beginAt s = .ok es ↔ Ready s es := by
  simp [beginAt,guard_success,Ready,and_assoc]

-- spec: fn.accessor.restore core.check.release
def gate (V : Type) := Stage.ofDecision (beginAt (V := V)) Ready begun

variable (types : Types V) (c : Cut V)

-- spec: fn.accessor.restore core.check.release
def fitsTypes (xs : Store V) : Except Unit (Store V) :=
  (types.check (outputs c.parts xs)).map (fun _ => xs)

-- spec: fn.accessor.restore core.check.release
theorem typed (xs ys : Store V) :
    fitsTypes types c xs = .ok ys ↔ types.valid (outputs c.parts xs) () ∧ xs = ys := by
  rw [fitsTypes,← Stage.accepts]
  cases types.check (outputs c.parts xs) <;> simp [Except.map]

-- spec: fn.accessor.restore core.check.release
def signature := Stage.ofDecision (fitsTypes types c)
  (fun xs ys => types.valid (outputs c.parts xs) () ∧ xs = ys) (typed types c)

-- spec: fn.accessor.restore core.check.release
def stage := ((gate V).thenDo (RestGather.stage c.parts)).thenDo (signature types c)

-- spec: fn.accessor.restore core.check.release
def Releases (s : Request V) (xs : Store V) :=
  s.target = .parent ∧ s.children = [] ∧ Allowed types c xs ∧ receipts c.parts xs = s.endings

-- spec: fn.accessor.restore core.check.release
theorem released (s : Request V) (xs : Store V) :
    (stage types c).check s = .ok xs ↔ Releases types c s xs := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,⟨_,⟨a,b,rfl⟩,h,r⟩,t,rfl⟩
    exact ⟨a,b,⟨h,t⟩,r⟩
  · rintro ⟨a,b,⟨h,t⟩,r⟩
    exact ⟨_,⟨_,⟨a,b,rfl⟩,h,r⟩,t,rfl⟩

-- spec: fn.accessor.restore core.check.release
theorem waiting (s : Request V) :
    (stage types c).check s = .error (.inl (.inl ())) ↔
    ¬(s.target = .parent ∧ s.children = []) := by
  rw [Stage.errors]
  exact ⟨fun n h => n ⟨_,h.1,h.2,rfl⟩,
         fun n ⟨_,a,b,_⟩ => n ⟨a,b⟩⟩

-- spec: fn.accessor.restore core.check.release
theorem partial_group (es : Endings V) (i : Nat) :
    (stage types c).check ⟨.component i,[],es⟩ = .error (.inl (.inl ())) :=
  (waiting ..).mpr (by simp)

-- spec: fn.accessor.restore core.check.release
theorem pending (es : Endings V) (i : Nat) (more : List Nat) :
    (stage types c).check ⟨.parent,i :: more,es⟩ = .error (.inl (.inl ())) :=
  (waiting ..).mpr (by simp)

-- spec: fn.accessor.restore core.check.release
theorem moved (es : Endings V) (m : (a,none) ∈ es) :
    (stage types c).check ⟨.parent,[],es⟩ = .error (.inl (.inr ())) := by
  rw [Stage.errors]
  exact ⟨es,⟨rfl,rfl,rfl⟩,(Stage.errors ..).mp (RestGather.missing c.parts es m)⟩

-- spec: fn.accessor.restore core.check.release
theorem arbitrary_write (mutation : Allowed types c xs) :
    (stage types c).check ⟨.parent,[],receipts c.parts xs⟩ = .ok xs :=
  (released ..).mpr ⟨rfl,rfl,mutation,rfl⟩

-- spec: fn.accessor.restore core.check.accessor-def core.check.release
theorem universal : Safe types c ↔
    ∀ s xs, (stage types c).check s = .ok xs → ∀ p ∈ c.parents, Restored p xs :=
  ⟨fun ok _ _ h => ok _ ((released ..).mp h).2.2.1,
   fun ok _ m => ok _ _ (arbitrary_write types c m)⟩

-- spec: fn.accessor.restore core.check.accessor-def core.check.release
theorem sound (proved : Body types sites) (site : sites c)
    (finish : (stage types c).check s = .ok xs) :
    s.target = .parent ∧ s.children = [] ∧ xs.map Prod.fst = c.parts.map Part.atHome ∧
    ∀ p ∈ c.parents, p.typed xs ∧ p.permissions xs ∧ p.invariant xs := by
  obtain ⟨a,b,allowed,_⟩ := (released ..).mp finish
  exact ⟨a,b,(footprint allowed.1).1,(universal ..).mp (proved c site) _ _ finish⟩

end Reference.Validity.RestRelease
