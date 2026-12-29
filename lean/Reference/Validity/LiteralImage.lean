import Reference.Validity.LiteralClass

/-! An abstract compiled image preserves every leaf, constructor tag and
field position. Type formation supplies the active fields (only the chosen
variant for an enum or union). The proof works for any number of occurrences
of any leaf reachable through that type, including a slice of any length.
Target encodings of primitive values and handles are parameters. -/
namespace Reference.Validity.LiteralImage
open LiteralClass

-- spec: types.class.literal
inductive Leaf : Ty → Ty → Prop where
  | base : Leaf (.base b) (.base b)
  | param : Leaf (.variableRef i) (.variableRef i)
  | tuple : t ∈ ts → Leaf t u → Leaf (.tuple ts) u
  | array : Leaf t u → Leaf (.array n t) u
  | slice : Leaf t u → Leaf (.slice t) u
  | derived : t ∈ ts → Leaf t u → Leaf (.derived d ts) u

-- spec: types.class.literal
theorem terminal (path : Leaf t u) (ok : Has bounds t) :
    (∃ b, u = .base b) ∨ (∃ i ∈ bounds, u = .variableRef i) := by
  induction path with
  | base => exact .inl ⟨_,rfl⟩
  | param => cases ok with | bound h => exact .inr ⟨_,h,rfl⟩
  | tuple m _ ih => cases ok with | tuple all => exact ih (all _ m)
  | array _ ih => cases ok with | array h => exact ih h
  | slice _ ih => cases ok with | slice h => exact ih h
  | derived m _ ih => cases ok with | derived _ _ all => exact ih (all _ m)

-- spec: types.class.literal
inductive Tree (A : Type) where
  | atom (t : Ty) (value : A)
  | node (tag : Nat) (fields : List (Tree A))

variable {A B : Type}

-- spec: types.class.literal
inductive Uses (t : Ty) : Tree A → Prop where
  | atom : Leaf t u → Uses t (.atom u x)
  | node : (∀ x ∈ xs, Uses t x) → Uses t (.node tag xs)

-- spec: types.class.literal
def translate (f : Ty → A → B) : Tree A → Tree B
  | .atom t x => .atom t (f t x)
  | .node tag fields => .node tag (fields.map (translate f))

variable (bounds : List Nat) (encode : Ty → A → B) (decode : Ty → B → A)

-- spec: types.class.literal
structure Preserves : Prop where
  primitive : ∀ b x, decode (.base b) (encode (.base b) x) = x
  parameter : ∀ i ∈ bounds, ∀ x, decode (.variableRef i) (encode (.variableRef i) x) = x

-- spec: types.class.literal
theorem round_trip (laws : Preserves bounds encode decode) (ok : Has bounds t)
    (shape : Uses t x) : translate decode (translate encode x) = x := by
  induction shape with
  | atom path =>
    rcases terminal path ok with ⟨b,rfl⟩ | ⟨i,h,rfl⟩
    · simp [translate, laws.primitive]
    · simp [translate, laws.parameter i h]
  | node all ih =>
    simp only [translate, List.map_map, Tree.node.injEq, true_and]
    exact List.map_congr_left (g := id) (fun x m => ih x m) |>.trans (List.map_id _)

-- spec: types.class.literal
def place (t : Ty) (x : Tree A) : Except Unit (Tree B) :=
  if member bounds t then .ok (translate encode x) else .error ()

-- spec: types.class.literal
theorem placement (t : Ty) (x : Tree A) (image : Tree B) :
    place bounds encode t x = .ok image ↔ Has bounds t ∧ image = translate encode x := by
  cases h : member bounds t <;> simp [place, ← membership, h, eq_comm]

-- spec: types.class.literal
def stage (t : Ty) : Stage {x : Tree A // Uses t x} (Tree B) Unit :=
  Stage.ofDecision (fun x => place bounds encode t x.val)
    (fun x y => Has bounds t ∧ y = translate encode x.val)
    (fun x => placement bounds encode t x.val)

-- spec: types.class.literal
theorem readable (laws : Preserves bounds encode decode) (shape : Uses t x)
    (written : place bounds encode t x = .ok image) : translate decode image = x := by
  obtain ⟨ok,rfl⟩ := (placement ..).mp written
  exact round_trip bounds encode decode laws ok shape

end Reference.Validity.LiteralImage
