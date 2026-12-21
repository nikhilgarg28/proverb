/-
A model of RFC 0085's `Val`: one type that holds the encoding of a value of
every storable type, trait values included, with the encoding injective at
each type.

The model is built inside Lean. Lean's `Type` stands for the plain types
(the sets below the smaller inaccessible κ₁ of the RFC's argument) and
`Type 1` for Proverb's first universe, where `Val` lives:

* `Code` describes the storable types: a plain type, `Val` itself,
  products, sums, lists, functions from a plain type, and trait values.
* `El c` is the type a code describes.
* `encode c : El c → Val` is injective (`encode_inj`), and `decode`
  recovers a value from its encoding (`decode_encode`). That is what a
  typed load needs.
* A trait value is a code paired with an encoding (`El .dyn`). It hides a
  storable type, its own kind included, and its encoding is injective too,
  so trait values are storable (issue Q5).
* `cantor`: no function from `Val → Prop` into `Val` is injective. A
  function type whose argument mentions `Val` has no code, and the
  restriction of `logic.store` is exactly what keeps it out.
-/
namespace Proverb.Machine.ValModel

/-- Codes of storable types. `plain A` is any plain type: one in `Type`,
which does not mention `Val`. -/
inductive Code : Type 1 where
  | plain : Type → Code
  | val : Code
  | prod : Code → Code → Code
  | sum : Code → Code → Code
  | list : Code → Code
  | fn : Type → Code → Code
  | dyn : Code

/-- The value type. Each constructor stores one shape of encoded data. -/
inductive Val : Type 1 where
  | base : (A : Type) → A → Val
  | pair : Val → Val → Val
  | inl : Val → Val
  | inr : Val → Val
  | list : List Val → Val
  | fn : (A : Type) → (A → Val) → Val
  | dyn : Code → Val → Val
  | guard : (A : Prop) → (A → Val) → Val

/-- The type a code describes. A trait value is the code of the type it
hides with that value's encoding. -/
def El : Code → Type 1
  | .plain A => ULift A
  | .val => Val
  | .prod a b => El a × El b
  | .sum a b => El a ⊕ El b
  | .list a => List (El a)
  | .fn A b => A → El b
  | .dyn => Code × Val

def encode : (c : Code) → El c → Val
  | .plain A, x => .base A x.down
  | .val, v => v
  | .prod a b, (x, y) => .pair (encode a x) (encode b y)
  | .sum _ _, .inl x => .inl (encode _ x)
  | .sum _ _, .inr y => .inr (encode _ y)
  | .list a, xs => .list (xs.map (encode a))
  | .fn A b, f => .fn A (fun x => encode b (f x))
  | .dyn, (c, v) => .dyn c v

theorem map_inj {α β : Type 1} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ xs ys : List α, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf x y h.1, map_inj f hf xs ys h.2]

/-- `Val::of_inj`: at one code, equal encodings mean equal values. -/
theorem encode_inj : ∀ (c : Code) (x y : El c), encode c x = encode c y → x = y
  | .plain A, ⟨a⟩, ⟨b⟩, h => by
    simp only [encode, Val.base.injEq, heq_eq_eq, true_and] at h
    rw [h]
  | .val, x, y, h => h
  | .prod a b, (x₁, x₂), (y₁, y₂), h => by
    simp only [encode, Val.pair.injEq] at h
    rw [encode_inj a x₁ y₁ h.1, encode_inj b x₂ y₂ h.2]
  | .sum a _, .inl x, .inl y, h => by
    simp only [encode, Val.inl.injEq] at h
    rw [encode_inj a x y h]
  | .sum _ b, .inr x, .inr y, h => by
    simp only [encode, Val.inr.injEq] at h
    rw [encode_inj b x y h]
  | .sum _ _, .inl _, .inr _, h => by simp [encode] at h
  | .sum _ _, .inr _, .inl _, h => by simp [encode] at h
  | .list a, xs, ys, h => by
    simp only [encode, Val.list.injEq] at h
    exact map_inj (encode a) (encode_inj a) xs ys h
  | .fn A b, f, g, h => by
    simp only [encode, Val.fn.injEq, heq_eq_eq, true_and] at h
    funext x
    exact encode_inj b (f x) (g x) (congrFun h x)
  | .dyn, (c, v), (d, w), h => by
    simp only [encode, Val.dyn.injEq] at h
    rw [h.1, h.2]

/-- A typed load: the value whose encoding a record holds, if any. -/
noncomputable def decode (c : Code) (v : Val) : Option (El c) :=
  open Classical in
  if h : ∃ x, encode c x = v then some (Classical.choose h) else none

theorem decode_encode (c : Code) (x : El c) : decode c (encode c x) = some x := by
  have h : ∃ y, encode c y = encode c x := ⟨x, rfl⟩
  simp only [decode, h, dite_true, Option.some.injEq]
  exact encode_inj c _ _ (Classical.choose_spec h)

/-- Packing a value into a trait value and reading it back at the same
type: what a method call on a stored trait value needs. -/
def pack (c : Code) (x : El c) : El .dyn := (c, encode c x)

noncomputable def unpack (c : Code) (t : El .dyn) : Option (El c) :=
  open Classical in
  if t.1 = c then decode c t.2 else none

theorem unpack_pack (c : Code) (x : El c) : unpack c (pack c x) = some x := by
  simp [unpack, pack, decode_encode]

/-- A value holding a trait value holding a value is storable, at any depth:
the code of a trait value is a code like any other. -/
example (x : El (.prod .dyn .val)) (y : El (.prod .dyn .val))
    (h : encode _ x = encode _ y) : x = y :=
  encode_inj _ x y h

/-- Cantor: nothing injects `Val → Prop` into `Val`. Such a type has no
code, and `logic.store` rejects it. -/
theorem cantor (f : (Val → Prop) → Val) (hf : ∀ p q, f p = f q → p = q) : False := by
  let S : Val → Prop := fun v => ∃ p, f p = v ∧ ¬ p v
  have hS : S (f S) ↔ ¬ S (f S) := by
    constructor
    · intro ⟨p, hp, hnp⟩
      rw [hf p S hp] at hnp
      exact hnp
    · intro hn
      exact ⟨S, rfl, hn⟩
  by_cases hs : S (f S)
  · exact hS.mp hs hs
  · exact hs (hS.mpr hs)

/-! ## The kernel's closure facts, by what they mean

The kernel's `Store T` (RFC 0085 `logic.store`) means that `T`'s values
encode injectively into `Val`, and `Plain T` that they do so into a type
of the smaller universe, which does not mention `Val`. Each closure fact
of the kernel's memory prelude is a theorem about those meanings, so no
fact is trusted beyond the model itself. A snapshot type is a telescope of
`PSigma`s ending in a marker (a function from a proposition and the
type's arguments to `PUnit`), so beside the formers for `Type`, a proof
field needs a sum over a proposition on either side and a function from a
proposition: the last three groups below. -/

/-- `Store T`: an injection of `T` into `Val`. -/
def StoreM (T : Type 1) : Prop := ∃ f : T → Val, ∀ x y, f x = f y → x = y

/-- `Plain T`: an injection of `T` into a type of the smaller universe. -/
def PlainM (T : Type 1) : Prop := ∃ (A : Type) (e : T → A), ∀ x y, e x = e y → x = y

/-- `Plain.store`. -/
theorem plain_store (T : Type 1) : PlainM T → StoreM T := by
  intro ⟨A, e, he⟩
  refine ⟨fun t => .base A (e t), fun x y h => he x y ?_⟩
  simpa using h

/-- `Store.val`. -/
theorem store_val : StoreM Val := ⟨id, fun _ _ h => h⟩

/-- `Store.sigma`. -/
theorem store_sigma (A : Type 1) (B : A → Type 1) :
    StoreM A → (∀ x, StoreM (B x)) → StoreM (PSigma B) := by
  intro ⟨f, hf⟩ hB
  let g := fun x => Classical.choose (hB x)
  have hg : ∀ x y z, g x y = g x z → y = z := fun x => Classical.choose_spec (hB x)
  refine ⟨fun p => .pair (f p.1) (g p.1 p.2), ?_⟩
  intro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [Val.pair.injEq] at h
  have hx := hf x x' h.1
  subst hx
  rw [hg x y y' h.2]

/-- `Store.pi`: a function from a plain type. -/
theorem store_pi (A : Type 1) (B : A → Type 1) :
    PlainM A → (∀ x, StoreM (B x)) → StoreM ((x : A) → B x) := by
  intro ⟨A0, e, he⟩ hB
  let g := fun x => Classical.choose (hB x)
  have hg : ∀ x y z, g x y = g x z → y = z := fun x => Classical.choose_spec (hB x)
  open Classical in
  let back : A0 → Option A := fun a => if h : ∃ x, e x = a then some (Classical.choose h) else none
  have hback : ∀ x, back (e x) = some x := by
    intro x
    have h : ∃ y, e y = e x := ⟨x, rfl⟩
    simp only [back, h, dite_true, Option.some.injEq]
    exact he _ _ (Classical.choose_spec h)
  let at_ (φ : (x : A) → B x) (a : A0) : Val :=
    match back a with
    | some x => g x (φ x)
    | none => .base PUnit ⟨⟩
  refine ⟨fun φ => .fn A0 (at_ φ), ?_⟩
  intro φ ψ h
  simp only [Val.fn.injEq, heq_eq_eq, true_and] at h
  funext x
  have hx := congrFun h (e x)
  simp only [at_, hback x] at hx
  exact hg x _ _ hx

/-- `Plain.sigma_prop` and `Store.sigma_prop`: a value with a proof about
it (an integer, a sequence with its length). -/
theorem plain_sigma_prop (A : Type 1) (P : A → Prop) : PlainM A → PlainM (PSigma P) := by
  intro ⟨A0, e, he⟩
  refine ⟨A0, fun p => e p.1, ?_⟩
  intro ⟨x, _⟩ ⟨y, _⟩ h
  have hxy := he x y h
  subst hxy
  rfl

theorem store_sigma_prop (A : Type 1) (P : A → Prop) : StoreM A → StoreM (PSigma P) := by
  intro ⟨f, hf⟩
  refine ⟨fun p => f p.1, ?_⟩
  intro ⟨x, _⟩ ⟨y, _⟩ h
  have hxy := hf x y h
  subst hxy
  rfl

/-- `Plain.prop_sigma` and `Store.prop_sigma`: a proof, then values that
may name it (a record whose first field is a proof). -/
theorem plain_prop_sigma (P : Prop) (B : P → Type 1) :
    (∀ h, PlainM (B h)) → PlainM (PSigma B) := by
  intro hB
  let A0 := fun h => Classical.choose (hB h)
  let e := fun h => Classical.choose (Classical.choose_spec (hB h))
  have he : ∀ h y z, e h y = e h z → y = z :=
    fun h => Classical.choose_spec (Classical.choose_spec (hB h))
  refine ⟨PSigma A0, fun p => ⟨p.1, e p.1 p.2⟩, ?_⟩
  intro ⟨h, y⟩ ⟨_, z⟩ hyz
  simp only [PSigma.mk.injEq, heq_eq_eq, true_and] at hyz
  rw [he h y z hyz]

theorem store_prop_sigma (P : Prop) (B : P → Type 1) :
    (∀ h, StoreM (B h)) → StoreM (PSigma B) := by
  intro hB
  let g := fun h => Classical.choose (hB h)
  have hg : ∀ h y z, g h y = g h z → y = z := fun h => Classical.choose_spec (hB h)
  refine ⟨fun p => g p.1 p.2, ?_⟩
  intro ⟨h, y⟩ ⟨_, z⟩ hyz
  rw [hg h y z hyz]

/-- `Plain.prop_pi` and `Store.prop_pi`: a function from a proof (a
snapshot's marker). -/
theorem plain_prop_pi (P : Prop) (B : P → Type 1) :
    (∀ h, PlainM (B h)) → PlainM ((h : P) → B h) := by
  intro hB
  let A0 := fun h => Classical.choose (hB h)
  let e := fun h => Classical.choose (Classical.choose_spec (hB h))
  have he : ∀ h y z, e h y = e h z → y = z :=
    fun h => Classical.choose_spec (Classical.choose_spec (hB h))
  refine ⟨(h : P) → A0 h, fun φ h => e h (φ h), ?_⟩
  intro φ ψ hφψ
  funext h
  exact he h _ _ (congrFun hφψ h)

theorem store_prop_pi (P : Prop) (B : P → Type 1) :
    (∀ h, StoreM (B h)) → StoreM ((h : P) → B h) := by
  intro hB
  let g := fun h => Classical.choose (hB h)
  have hg : ∀ h y z, g h y = g h z → y = z := fun h => Classical.choose_spec (hB h)
  refine ⟨fun φ => .guard P (fun h => g h (φ h)), ?_⟩
  intro φ ψ hφψ
  simp only [Val.guard.injEq, heq_eq_eq, true_and] at hφψ
  funext h
  exact hg h _ _ (congrFun hφψ h)

end Proverb.Machine.ValModel
