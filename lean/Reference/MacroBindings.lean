/-!
The part of typed placement that links `Var` splices (RFC 0016,
`macro.value.var` and `macro.template.scope`). A key names the result of
one evaluation of the constructor. A local names one placement of its
binding. Two placements can come from one evaluated expression. Types are
indices in the *destination* table, after generic substitution.
-/

namespace Reference.Place.Bindings

structure Handle where
  key : Nat
  display : String
  index : Option Nat
  receiver : Bool := false
  deriving Repr

structure Binding where
  key : Nat
  destination : Nat
  ty : Nat
  writable : Bool := false
  deriving BEq, Repr

structure Scope where
  /-- The first available local in the destination declaration. -/
  next : Nat
  active : List Binding := []

inductive Error where
  | outside
  | wrongType
  | wrongPosition
  | readOnly
  deriving BEq, Repr

def fits (h : Handle) (ty : Nat) : Bool :=
  h.index.all (· == ty)

/-- Called after the initializer, in the scope of the new declaration.
An unnamed index takes the type from that declaration. -/
def bind (s : Scope) (h : Handle) (ty : Nat) (receiver := false) (writable := false) : Except Error Scope := do
  if h.receiver != receiver then throw .wrongPosition
  unless fits h ty do throw .wrongType
  return ⟨s.next + 1, ⟨h.key, s.next, ty, writable⟩ :: s.active⟩

/-- Only the compiler's splice for the same value can use this route.
An ordinary caller expression already has its own resolved locals. -/
def resolve (s : Scope) (h : Handle) (ty : Nat) (write := false) : Except Error Nat := do
  let some b := s.active.find? (·.key == h.key) | throw .outside
  unless b.ty == ty && fits h ty do throw .wrongType
  if write && !b.writable then throw .readOnly
  return b.destination

/-- Rebinding a local does not grant a mutable place inside the
declaration or code it describes. The path records the resolved projections. -/
inductive Projection where
  | ordinary | metadata
  deriving BEq

def projected (s : Scope) (h : Handle) (ty : Nat) (path : List Projection)
    (write : Bool) : Except Error Nat := do
  let dst ← resolve s h ty write
  if write && path.contains .metadata then throw .readOnly
  return dst

/-- Leaving a block or a filler discards bindings and keeps the locals
allocated in its body. -/
def leave (outer inner : Scope) : Scope :=
  { outer with next := inner.next }

/-- A statement quotation contributes statements directly. A filler
or a written block introduces its own scope. In either case allocated
locals stay distinct from all following allocations. -/
inductive Boundary where
  | fragment
  | nested

def finish (kind : Boundary) (outer inner : Scope) : Scope :=
  match kind with
  | .fragment => inner
  | .nested => leave outer inner

theorem fragment_continues (outer inner : Scope) (h : Handle) (ty : Nat) :
    resolve (finish .fragment outer inner) h ty = resolve inner h ty := rfl

theorem nested_restores (outer inner : Scope) (h : Handle) (ty : Nat) :
    resolve (finish .nested outer inner) h ty = resolve outer h ty := rfl

theorem label_independent (s : Scope) (h : Handle) (t : Nat) (other : String) :
    resolve s { h with display := other } t = resolve s h t := rfl

theorem local_scope (outer inner : Scope) (h : Handle) (t : Nat) :
    resolve (leave outer inner) h t = resolve outer h t := rfl

theorem declared (s : Scope) (h : Handle) (t : Nat) (ok : fits h t = true) :
    (bind s h t h.receiver >>= fun next => resolve next h t) = .ok s.next := by
  simp [bind, resolve, ok, List.find?]
  rfl

theorem declared_mutable (s : Scope) (h : Handle) (t : Nat) (ok : fits h t = true) :
    (bind s h t h.receiver true >>= fun next => resolve next h t true) = .ok s.next := by
  simp [bind, resolve, ok, List.find?]
  rfl

theorem declared_read_only (s : Scope) (h : Handle) (t : Nat) (ok : fits h t = true) :
    (bind s h t h.receiver >>= fun next => resolve next h t true) = .error .readOnly := by
  simp [bind, resolve, ok, List.find?]
  rfl

theorem repeat_fresh (s : Scope) (h : Handle) (t : Nat) (ok : fits h t = true) :
    (do
      let first ← bind s h t h.receiver
      let second ← bind (leave s first) h t h.receiver
      return (← resolve first h t, ← resolve second h t)) =
        (Except.ok (s.next, s.next + 1) : Except Error (Nat × Nat)) := by
  simp [bind, resolve, leave, ok, List.find?]
  rfl

/-- A heterogeneous element list has no expected type at its declaration.
    Retrieve the active binding, leaving validation of the resulting type
    to the list consumer. No fresh type is chosen by the guest. -/
def element (s : Scope) (h : Handle) : Except Error (Nat × Nat) := do
  let some b := s.active.find? (·.key == h.key) | throw .outside
  let dst ← resolve s h b.ty
  return (dst, b.ty)

theorem element_declared (s : Scope) (h : Handle) (t : Nat) (ok : fits h t = true) :
    (bind s h t h.receiver >>= fun next => element next h) = .ok (s.next, t) := by
  simp [bind, element, resolve, ok, List.find?]
  rfl

theorem element_restored (outer inner : Scope) (h : Handle) :
    element (leave outer inner) h = element outer h := rfl

end Reference.Place.Bindings
