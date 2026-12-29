import Reference.Validity.CaptureSyntax

/-! Resolve against the two outer namespaces before introducing the
closure's parameters. A receiver is a local, never a type spelling.
Type lookup can fail even with a syntactically correct type. -/
namespace Reference.Validity.CaptureResolution
open CaptureSyntax
open PermissionPlan (Mode)

-- spec: fn.capture.entry
structure Environment where
  receiver : Option Nat
  locals : Nat → Option Nat
  types : Nat → Option Nat
  composite : Nat → Option Nat

-- spec: fn.capture.entry
inductive Binding where
  | value (mode : Mode) (home : Nat)
  | mutable (home : Nat)
  | byType (mode : Mode) (ty : Nat)

-- spec: fn.capture.entry
inductive Local (s : Environment) : Term → Nat → Prop where
  | receiver : s.receiver = some v → Local s .receiver v
  | name : s.locals n = some v → Local s (.name n) v

-- spec: fn.capture.entry
inductive AsType (s : Environment) : Term → Nat → Prop where
  | bare : s.locals n = none → s.types n = some a → AsType s (.name n) a
  | compound : s.composite i = some a → AsType s (.compound i) a

-- spec: fn.capture.entry
inductive Resolves (s : Environment) : Entry → Binding → Prop where
  | value : Local s t v → Resolves s (.use m t) (.value m v)
  | mutable : Local s t v → Resolves s (.mutable t) (.mutable v)
  | type : AsType s t a → Resolves s (.use m t) (.byType m a)

-- spec: fn.capture.entry
def lookup (s : Environment) : Term → Option Nat
  | .name n => s.locals n
  | .receiver => s.receiver
  | .compound _ => none

-- spec: fn.capture.entry
def typeOf (s : Environment) : Term → Option Nat
  | .name n => s.types n
  | .receiver => none
  | .compound i => s.composite i

-- spec: fn.capture.entry
theorem local_iff (s : Environment) (t : Term) (v : Nat) :
    lookup s t = some v ↔ Local s t v := by
  constructor
  · cases t <;> first | exact Local.receiver | exact Local.name | intro h; cases h
  · intro h; cases h <;> assumption

-- spec: fn.capture.entry
theorem type_iff (s : Environment) (t : Term) (a : Nat) :
    lookup s t = none ∧ typeOf s t = some a ↔ AsType s t a := by
  constructor
  · rintro ⟨h,g⟩; cases t with
    | receiver => cases g
    | name => exact .bare h g
    | compound => exact .compound g
  · intro h; cases h <;> exact ⟨by first | assumption | rfl,by assumption⟩

-- spec: fn.capture.entry
def resolve (s : Environment) : Entry → Except Unit Binding
  | .mutable t => match lookup s t with
    | some v => .ok (.mutable v)
    | none => .error ()
  | .use m t => match lookup s t with
    | some v => .ok (.value m v)
    | none => match typeOf s t with
      | some a => .ok (.byType m a)
      | none => .error ()

-- spec: fn.capture.entry
theorem resolved (s : Environment) (x : Entry) (y : Binding) :
    resolve s x = .ok y ↔ Resolves s x y := by
  constructor
  · cases x with
    | mutable t =>
      rw [resolve]; cases e : lookup s t <;> intro h <;> cases h
      exact .mutable ((local_iff ..).mp e)
    | use m t =>
      rw [resolve]; cases e : lookup s t with
      | some => intro h; cases h; exact .value ((local_iff ..).mp e)
      | none =>
        cases f : typeOf s t <;> intro h <;> cases h
        exact .type ((type_iff ..).mp ⟨e,f⟩)
  · intro h; cases h with
    | value g | mutable g => rw [resolve,(local_iff ..).mpr g]
    | type g =>
      obtain ⟨e,f⟩ := (type_iff ..).mpr g
      rw [resolve,e,f]

-- spec: fn.capture.entry
def resolveAll (s : Environment) (xs : List Entry) := xs.mapM (resolve s)

-- spec: fn.capture.entry
theorem bindings (s : Environment) (xs : List Entry) (ys : List Binding) :
    resolveAll s xs = .ok ys ↔ Each (Resolves s) xs ys :=
  traverse _ _ xs (fun x _ => resolved s x) ys

-- spec: fn.capture.entry
def stage (s : Environment) :=
  Stage.ofDecision (resolveAll s) (Each (Resolves s)) (bindings s)

-- spec: syntax.capture.entry fn.capture.entry
def pipeline (s : Environment) := CaptureSyntax.stage.thenDo (stage s)

-- spec: syntax.capture.entry fn.capture.entry
theorem interpreted (s : Environment) (xs : List Raw) (ys : List Binding) :
    (pipeline s).check xs = .ok ys ↔
    ∃ es, Each Parses xs es ∧ Each (Resolves s) es ys := Stage.accepts ..

-- spec: fn.capture.entry
theorem priority {s : Environment} (h : s.locals n = some v) (m : Mode) :
    resolve s (.use m (.name n)) = .ok (.value m v) :=
  (resolved ..).mpr (.value (.name h))

-- spec: fn.capture.entry
theorem unknown (h : lookup s t = none) (g : typeOf s t = none) (m : Mode) :
    resolve s (.use m t) = .error () := by rw [resolve,h,g]

-- spec: fn.capture.entry
theorem mutable_only (h : lookup s t = none) :
    resolve s (.mutable t) = .error () := by rw [resolve,h]

end Reference.Validity.CaptureResolution
