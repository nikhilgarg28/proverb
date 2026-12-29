import Reference.Validity.PermissionInput
import Reference.Validity.SignatureRefs

/-! Projection of a resolved signature onto entry determination.
Nodes carry their resolved identities. Each argument type already
matched at its rigid constructors annotates each generic occurrence
with the actual subterm at that position. The subterm is interned in
its own sort. Occurrences under projections or operators retain the
formal parameter but supply no candidate. -/
namespace Reference.Validity.DetermineTree
open SignatureRefs

-- spec: fn.contract.determined
inductive Key where
  | type (id : Nat)
  | logical (id : Nat)
  deriving DecidableEq

-- spec: fn.contract.determined
inductive Barrier where
  | associated (id : Nat)
  | operator (id : Nat)
  deriving DecidableEq

-- spec: fn.contract.determined fn.contract.determined.gives
inductive Term (A : Type) where
  | fixed (tag : Nat)
  | ref (whereFrom : Root)
  | generic (value : A)
  | app (head arg : Term A)
  | hidden (byNode : Barrier) (inside : Term A)
  deriving DecidableEq

variable {A B : Type}

-- spec: fn.contract.determined fn.contract.determined.gives
def map (f : A → B) : Term A → Term B
  | .fixed x => .fixed x
  | .ref r => .ref r
  | .generic a => .generic (f a)
  | .app a b => .app (map f a) (map f b)
  | .hidden k a => .hidden k (map f a)

-- spec: fn.contract.determined fn.contract.determined.gives
def params : Term A → List A
  | .fixed _ | .ref _ => []
  | .generic a => [a]
  | .app a b => params a ++ params b
  | .hidden _ a => params a

-- spec: fn.contract.determined fn.contract.determined.gives
def refs : Term A → List Root
  | .fixed _ | .generic _ => []
  | .ref r => [r]
  | .app a b => refs a ++ refs b
  | .hidden _ a => refs a

-- spec: fn.contract.determined fn.contract.determined.gives
theorem names (f : A → B) (t : Term A) : refs (map f t) = refs t := by
  induction t <;> simp_all only [map,refs]

-- spec: fn.contract.determined fn.contract.determined.gives
theorem positions (f : A → B) (t : Term A) : params (map f t) = (params t).map f := by
  induction t <;> simp_all only [map,params,List.map_nil,List.map_cons,List.map_append]

-- spec: fn.contract.determined
abbrev Input := Term (Key × Nat)

-- spec: fn.contract.determined
def read (p : Key) : Input → List Nat
  | .generic (q,v) => if p = q then [v] else []
  | .app x y => read p x ++ read p y
  | .fixed _ | .ref _ | .hidden _ _ => []

-- spec: fn.contract.determined
inductive Shows (p : Key) (v : Nat) : Input → Prop where
  | here : Shows p v (.generic (p,v))
  | left : Shows p v x → Shows p v (.app x y)
  | right : Shows p v y → Shows p v (.app x y)

-- spec: fn.contract.determined
theorem shown (p : Key) (t : Input) (v : Nat) : v ∈ read p t ↔ Shows p v t := by
  constructor
  · induction t with
    | generic pair =>
      cases pair
      simp only [read]; split
      · simp only [List.mem_singleton]; rintro rfl; subst_vars; exact .here
      · simp
    | app a b ha hb =>
      rw [read,List.mem_append]
      exact fun h => h.elim (fun x => .left (ha x)) (fun x => .right (hb x))
    | fixed | ref | hidden => simp [read]
  · intro s
    induction s with
    | here => simp [read]
    | left _ h => exact List.mem_append.mpr (.inl h)
    | right _ h => exact List.mem_append.mpr (.inr h)

-- spec: fn.contract.determined
inductive Visible (p : Key) : Term Key → Prop where
  | here : Visible p (.generic p)
  | left : Visible p x → Visible p (.app x y)
  | right : Visible p y → Visible p (.app x y)

-- spec: fn.contract.determined
theorem visible (p : Key) (t : Input) :
    Visible p (map Prod.fst t) ↔ ∃ v, Shows p v t := by
  constructor
  · induction t with
    | generic pair =>
      rcases pair with ⟨q,v⟩
      intro h; cases h; exact ⟨v,.here⟩
    | app x y a b =>
      intro h
      cases h with
      | left h => obtain ⟨v,h⟩ := a h; exact ⟨v,.left h⟩
      | right h => obtain ⟨v,h⟩ := b h; exact ⟨v,.right h⟩
    | fixed | ref | hidden => intro h; cases h
  · rintro ⟨_,h⟩
    induction h with
    | here => exact .here
    | left _ h => exact .left h
    | right _ h => exact .right h

end Reference.Validity.DetermineTree
