-- Each recursive `inductive` here is refused by Lean 4.36, for the reason
-- above it.
structure Ptr where addr : Nat
inductive Opt (A : Type) | none | some (a : A)
opaque PtrTo : Type → Type
opaque sizeOf' : Type → Nat

-- today's encoding: nested pairs, where a later proof uses an earlier field
inductive Encoded : Type
  | mk (value : Nat) (next : Opt (@PSigma.{1,1} Nat fun a : Nat =>
      @PSigma.{1,1} Ptr fun p : Ptr => { _t : Encoded // p.addr = a }))

-- a pointer whose type names what it points to
structure BoxP (T : Type) where
  ptr : PtrTo T
  value : T
inductive ByPointer | mk (next : Opt (BoxP ByPointer))

-- a layout stated by the snapshot type
structure BoxL (T : Type) where
  n : Nat
  sized : n = sizeOf' T
  value : T
inductive ByLayout | mk (next : Opt (BoxL ByLayout))

-- a logical argument that names a field beside it, and that a field needs
structure Tagged (T : Type) (n : Nat) where
  item : T
  m : Nat
  ok : m = n
structure Buf (T : Type) where
  n : Nat
  s : Tagged T n
inductive ByIndex | mk (next : Opt (Buf ByIndex))

-- a proof field about the elements
structure Pair (T : Type) where
  x : T
  y : T
  same : x = y
inductive ByProof | mk (next : Opt (Pair ByProof))

-- an array as it is written today: a list with the proof of its length
def len {A : Type} : List A → Nat | [] => 0 | _ :: t => 1 + len t
structure Arr (T : Type) where
  items : List T
  sized : len items = 4
inductive ByArray | mk (kids : Arr (Opt ByArray))

-- a function from the element
structure Pred (T : Type) where
  p : T → Prop
inductive ByFunction | mk (next : Pred ByFunction)

-- a proof about a container of the elements, which names no element
structure NonEmpty (T : Type) where
  v : List T
  ok : 0 < len v
inductive ByLength | mk (kids : Opt (NonEmpty ByLength))
