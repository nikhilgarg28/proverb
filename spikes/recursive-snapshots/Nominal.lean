-- The form RFC 0108 proposes, with the fields that `std::boxed` and `std::vec`
-- have in PR #463. One inductive type per runtime struct, over its type
-- parameters and their layouts. A pointer's type has no parameter.
structure Layout where
  size : Nat
  align : Nat
structure Ptr where addr : Nat
inductive Opt (A : Type) | none | some (a : A)
inductive L (A : Type) | nil | cons (a : A) (t : L A)
inductive Slot (T : Type) | uninit | init (v : T)
-- `Claim<K, I, G, i>`: no field's type uses the index `i`, or the state that
-- its seal is about, so neither is a parameter here
structure Seal (G : Type) where u : Unit
structure Claim (K I G : Type) where
  state : G
  sealed : Seal G
structure Heap where u : Unit
structure Full (T : Type) where value : T
structure Live (T : Type) where slots : L (Slot T)
structure LiveRun (T : Type) where
  claim : Claim Heap (Nat × Nat × Nat) (Live T)
-- `Spent<a, n>`: `fits` is about `n`, so `n` stays a parameter
structure Spent (n : Nat) where
  al : Nat
  power : ∃ k, al = 2 ^ k
  start : Nat
  sz : Nat
  cnt : Nat
  fits : sz * cnt = n
structure Receipt where
  issuer : Nat
  al : Nat
structure Box (T : Type) (ly : Layout) (id : Nat) where
  ptr : Ptr
  a : Nat
  «at» : ptr.addr = a
  cell : Claim Heap Nat (Full T)
  n : Nat
  sized : n = ly.size
  rest : Spent n
  carved : rest.sz = ly.size ∧ rest.cnt = 1
  ticket : Receipt
  «from» : ticket.issuer = id ∧ ticket.al = rest.al
structure Vec (T : Type) (ly : Layout) (id : Nat) where
  ptr : Ptr
  a : Nat
  «at» : ptr.addr = a
  len : Nat
  cap : Nat
  fits : len ≤ cap
  l : Nat
  counted : l = len
  c : Nat
  capped : c = cap
  spare : Nat
  split : c = l + spare
  run : LiveRun T
  n : Nat
  sized : n = c * ly.size
  rest : Spent n
  carved : rest.sz = ly.size ∧ rest.cnt = c
  aligned : ly.align ≤ rest.al
  ticket : Receipt
  «from» : ticket.issuer = id ∧ ticket.al = rest.al

opaque globalId : Nat

-- Layouts, computed from the fields before any snapshot type is declared.
-- The numbers are those of `repr(C)`, with `Option<Box<_>>` in 8 bytes. What
-- matters here is only that they do not mention a snapshot type.
def up (n a : Nat) : Nat := (n + a - 1) / a * a
def pair (a b : Layout) : Layout :=
  let al := Nat.max a.align b.align
  ⟨up (up a.size b.align + b.size) al, al⟩
def u32L : Layout := ⟨4, 4⟩
def optBoxL : Layout := ⟨8, 8⟩
def vecL : Layout := ⟨24, 8⟩
def nodeL : Layout := pair u32L optBoxL
def binL : Layout := pair u32L (pair optBoxL optBoxL)
def roseL : Layout := pair u32L vecL
def gnodeL (t : Layout) : Layout := pair t optBoxL

-- a list, a two-child tree, a tree through a vector and a generic list
inductive Node | mk (value : Nat) (next : Opt (Box Node nodeL globalId))
inductive Bin | mk (value : Nat) (left right : Opt (Box Bin binL globalId))
inductive Rose | mk (value : Nat) (kids : Vec Rose roseL globalId)
inductive GNode (T : Type) (t : Layout)
  | mk (value : T) (next : Opt (Box (GNode T t) (gnodeL t) globalId))
-- a proof about a pointer to the type itself
inductive Held | mk (p : Ptr) (a : Nat) (h : p.addr = a) (next : Opt (Box Held nodeL globalId))

-- a scope that refers to its parent: `Ref<k, T>` captures the model of `T`,
-- which for such a type is its snapshot
structure Ref (M : Type) where
  pointer : Ptr
  captured : M
inductive ScopeS | mk (value : Nat) (parent : Opt (Ref ScopeS))

-- the block of a node's box has the size that the fields give
example (b : Box Node nodeL globalId) : b.n = 16 := b.sized
example (b : Box (GNode Nat u32L) (gnodeL u32L) globalId) : b.n = 16 := b.sized

-- generic code meets the same type: no conversion
def Box.value {T s i} (b : Box T s i) : T := b.cell.state.value
def Node.value : Node → Nat | .mk v _ => v
example (x : Nat) : (Node.mk x .none).value = x := rfl
example (b : Box Node nodeL globalId) (v : Nat) (h : b.value.value = v) :
    b.cell.state.value.value = v := h
def sum : Node → Nat
  | .mk v .none => v
  | .mk v (.some b) => v + sum b.cell.state.value
theorem sum_cons (v : Nat) (b : Box Node nodeL globalId) :
    sum (.mk v (.some b)) = v + sum b.value := by rw [sum]; rfl
#print axioms sum_cons

-- the size of a box, field by field, given its element's: one for each struct
def Box.size_by {T s i} (f : T → Nat) (b : Box T s i) : Nat :=
  1 + 1 + (1 + (1 + f b.value) + 1) + 1 + 1
theorem Box.smaller {T s i} (f : T → Nat) (b : Box T s i) : f b.value < b.size_by f := by
  simp only [Box.size_by]; omega
