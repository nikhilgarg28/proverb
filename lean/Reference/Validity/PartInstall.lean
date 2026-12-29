import Reference.Validity.Traversal

/-! After evaluation of the right operand and establishment of a
writable location. A missing value is a hole, not a linear value.
The trace contains a drop obligation even when its run-time action
is empty. Core replace by itself returns the old value to its caller. -/
namespace Reference.Validity.PartInstall

-- spec: values.open.assign values.element.move mach.assign core.check.replace
inductive Event (A : Type) where
  | install (v : A)
  | drop (v : A)

-- spec: values.open.assign values.element.move mach.assign
structure Request (A : Type) where
  old : Option A
  newValue : A

variable {A : Type} (discard : A → Bool)

-- spec: values.open.assign values.element.move mach.assign
inductive Plan : Request A → List (Event A) → Prop where
  | fill : Plan ⟨none,v⟩ [.install v]
  | replace : discard x = true → Plan ⟨some x,v⟩ [.install v,.drop x]

-- spec: values.open.assign values.element.move mach.assign
def assign : Request A → Except Unit (List (Event A))
  | ⟨none,v⟩ => .ok [.install v]
  | ⟨some x,v⟩ =>
    if discard x then .ok [.install v,.drop x] else .error ()

-- spec: values.open.assign values.element.move mach.assign
theorem planned (q : Request A) (xs : List (Event A)) :
    assign discard q = .ok xs ↔ Plan discard q xs := by
  constructor
  · rcases q with ⟨_|x,v⟩
    · intro h; cases h; exact .fill
    · rw [assign,guard_success,Except.ok.injEq]
      rintro ⟨ok,rfl⟩; exact .replace ok
  · intro p; cases p with
    | fill => rfl
    | replace h => simp [assign,h]

-- spec: values.open.assign values.element.move mach.assign
def stage : Stage (Request A) (List (Event A)) Unit :=
  Stage.ofDecision (assign discard) (Plan discard) (planned discard)

-- spec: values.open.assign values.element.move mach.assign
theorem linear (x v : A) (h : discard x = false) :
    assign discard ⟨some x,v⟩ = .error () ∧
    assign discard ⟨none,v⟩ = .ok [.install v] := by simp [assign,h]

/-- A cell is the projection of a store to the value, with an arbitrary
representation invariant supplied by the surrounding memory rule. -/
-- spec: values.open.assign values.element.move mach.assign core.check.replace
structure Location (S A : Type) where
  read : S → Option A
  install : S → A → S
  after : ∀ s v, read (install s v) = some v

variable {S : Type} (p : Location S A)

-- spec: values.open.assign values.element.move mach.assign core.check.replace
def exchange (s : S) (v : A) : Except Unit (S × A) :=
  match p.read s with
  | some x => .ok (p.install s v,x)
  | none => .error ()

-- spec: values.open.assign values.element.move mach.assign core.check.replace
theorem exchanged (s t : S) (x v : A) :
    exchange p s v = .ok (t,x) ↔ p.read s = some x ∧ p.install s v = t := by
  cases e : p.read s <;> simp [exchange,e,and_comm]

-- spec: values.open.assign values.element.move mach.assign
def execute (drop : S → A → Except Unit S) : S → List (Event A) → Except Unit S
  | s,[] => .ok s
  | s,.install v :: es => execute drop (p.install s v) es
  | s,.drop x :: es => do
    let t ← drop s x
    execute drop t es

-- spec: values.open.assign values.element.move mach.assign core.check.replace
theorem before_drop (s : S) (x v : A) (hit : p.read s = some x) (ok : discard x = true)
    (drop : S → A → Except Unit S) (books : S → Prop)
    (stable : ∀ s v, books s → books (p.install s v)) (valid : books s) :
    let t := p.install s v
    exchange p s v = .ok (t,x) ∧ p.read t = some v ∧ books t ∧
    ∃ events, assign discard ⟨p.read s,v⟩ = .ok events ∧
      execute p drop s events = drop t x := by
  intro t
  refine ⟨(exchanged ..).mpr ⟨hit,rfl⟩,p.after ..,stable s v valid,
    [.install v,.drop x],by simp [hit,assign,ok],?_⟩
  cases e : drop (p.install s v) x <;> simp only [execute,e] <;> rfl

-- spec: values.open.assign
theorem fill (s : S) (v : A) (hole : p.read s = none)
    (drop : S → A → Except Unit S) :
    exchange p s v = .error () ∧
    (assign discard ⟨p.read s,v⟩ >>= execute p drop s) = .ok (p.install s v) ∧
    p.read (p.install s v) = some v := by
  rw [hole]
  exact ⟨by simp [exchange,hole],rfl,p.after ..⟩

end Reference.Validity.PartInstall
