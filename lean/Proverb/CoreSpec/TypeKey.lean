import Proverb.CoreSpec.Syntax

/-! # Type keys (`logic.typeid`)

`typeid<T>()` gives each type without logical indices a key: a tree of
atoms under binary applications, the library's `TypeId`. A type's key is its
constructor's atom applied to its parts' keys in order (`spine`), a const
argument's the atom of its number under an atom of its own, or its type's
key and its value's (`dataKey`); a path is the
atom `0` applied to its UTF-8 bytes. A type parameter's key is whatever
`param` gives (the kernel reads it from the parameter's `Typed`
dictionary). A type with a logical index, a dependent tuple, a function
pointer, a trait value or an associated type has none.

The encoding is generic in the carrier (`KeyAlg`): the kernel builds kernel
terms, this file proves things about any carrier whose atoms and
applications are injective and distinct (`KeyAlg.Lawful`). The theorem that
matters is `key_inj`: two ground types with the same key are the same type,
the evidence they carry left out (`bare`), as in every comparison of types
(`core.check.evidence`).
It is what keeps two Corps' blocks apart, each Corp's books seeing only the
blocks tagged with its own key. -/

namespace Proverb.CoreSpec.TypeKey

/-- A carrier for keys: atoms and applications. -/
structure KeyAlg (α : Type) where
  atom : Nat → α
  app : α → α → α

/-- Atoms and applications are injective and never equal. -/
structure KeyAlg.Lawful {α : Type} (A : KeyAlg α) : Prop where
  atom_inj : ∀ {m n}, A.atom m = A.atom n → m = n
  app_inj : ∀ {f x g y}, A.app f x = A.app g y → f = g ∧ x = y
  atom_ne_app : ∀ {n f x}, A.atom n ≠ A.app f x

variable {α : Type} (A : KeyAlg α)

/-- `head` applied to `parts` in order. -/
def spine (head : Nat) (parts : List α) : α := parts.foldl A.app (A.atom head)

/-- A path's key: its UTF-8 bytes under the atom `0`. -/
def path (name : String) : α := spine A 0 (name.toUTF8.data.toList.map fun b => A.atom b.toNat)

/-- A constant's key, its kind first. -/
def constKey : Const → α
  | .int v w s z => spine A 0 [A.atom v.toNat, A.atom (-v).toNat, A.atom w, A.atom (if s then 1 else 0), A.atom (if z then 1 else 0)]
  | .bool b => spine A 1 [A.atom (if b then 1 else 0)]
  | .char n => spine A 2 [A.atom n]
  | .unit => spine A 3 []
  | .str s => spine A 4 [path A s]

mutual
/-- The key of a value in a type (`core.check.const.arg`), its shape first.
An argument names no static and no module, so neither has one. -/
def dataKey : Datum → Option α
  | .const c => some (spine A 0 [constKey A c])
  | .fields xs => (dataKeys xs).map fun ks => spine A 1 ks
  | .variant v xs => (dataKeys xs).map fun ks => spine A 2 (path A v :: ks)
  | .array xs => (dataKeys xs).map fun ks => spine A 3 ks
  | .repeated x => (dataKey x).map fun k => spine A 4 [k]
  | .handle x => (dataKey x).map fun k => spine A 5 [k]
  | .slice n x => (dataKey x).map fun k => spine A 6 [A.atom n, k]
  | .address _ | .within .. => none

/-- The keys of a list of values, all or none. -/
def dataKeys : List Datum → Option (List α)
  | [] => some []
  | x :: xs => match dataKey x, dataKeys xs with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

section
variable {Tm LT : Type} (param : String → Option α)

mutual
/-- A type's key, a type parameter's by `param`. -/
def enc : CTy Tm LT → Option α
  | .param a => param a
  | .named n ts [] _ => (encs ts).map fun ks => spine A 1 (path A n :: ks)
  | .int w s z => some (spine A 2 [A.atom w, A.atom (if s then 1 else 0), A.atom (if z then 1 else 0)])
  | .bool => some (spine A 3 [])
  | .char => some (spine A 4 [])
  | .float w => some (spine A 5 [A.atom w])
  | .str => some (spine A 6 [])
  | .never => some (spine A 7 [])
  | .ptr t => (enc t).map fun k => spine A 8 [k]
  | .array t (.lit n) => (enc t).map fun k => spine A 9 [k, A.atom n]
  | .slice t => (enc t).map fun k => spine A 10 [k]
  | .const (.lit n) => some (spine A 12 [A.atom n])
  | .value t (.data d) => match enc t, dataKey A d with
    | some k, some d => some (spine A 14 [k, d])
    | _, _ => none
  | .static t => (enc t).map fun k => spine A 13 [k]
  | .tuple ts [] => (encs ts).map fun ks => spine A 11 ks
  | _ => none

/-- The keys of a list of types, all or none. -/
def encs : List (CTy Tm LT) → Option (List α)
  | [] => some []
  | t :: ts => match enc t, encs ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end
end

/-! ## Spines -/

/-- `spine` built from the last part. -/
def spineR (head : Nat) : List α → α
  | [] => A.atom head
  | x :: rs => A.app (spineR head rs) x

theorem foldl_spineR (h : Nat) (ps rs : List α) :
    ps.foldl A.app (spineR A h rs) = spineR A h (ps.reverse ++ rs) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x ps ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (x :: rs)

theorem spine_eq (h : Nat) (ps : List α) : spine A h ps = spineR A h ps.reverse := by
  have := foldl_spineR A h ps []
  simpa [spine, spineR] using this

variable {A}

theorem spineR_inj (L : A.Lawful) {h h' : Nat} {rs rs' : List α} :
    spineR A h rs = spineR A h' rs' → h = h' ∧ rs = rs' := by
  induction rs generalizing rs' with
  | nil =>
    cases rs' with
    | nil => intro e; exact ⟨L.atom_inj e, rfl⟩
    | cons _ _ => intro e; exact absurd e L.atom_ne_app
  | cons x rs ih =>
    cases rs' with
    | nil => intro e; exact absurd e.symm L.atom_ne_app
    | cons y rs' =>
      intro e
      obtain ⟨hr, hx⟩ := L.app_inj e
      have := ih hr
      exact ⟨this.1, by rw [hx, this.2]⟩

theorem spine_inj (L : A.Lawful) {h h' : Nat} {ps ps' : List α} :
    spine A h ps = spine A h' ps' → h = h' ∧ ps = ps' := by
  rw [spine_eq, spine_eq]
  intro e
  have := spineR_inj L e
  exact ⟨this.1, List.reverse_inj.mp this.2⟩

theorem map_atom_inj (L : A.Lawful) {xs ys : List UInt8} :
    xs.map (fun b => A.atom b.toNat) = ys.map (fun b => A.atom b.toNat) → xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq]
      intro ⟨hx, hr⟩
      exact ⟨UInt8.toNat_inj.mp (L.atom_inj hx), ih hr⟩

theorem path_inj (L : A.Lawful) {n n' : String} : path A n = path A n' → n = n' := by
  intro e
  have hm := map_atom_inj L (spine_inj L e).2
  have hb : n.toUTF8 = n'.toUTF8 := by
    revert hm
    cases n.toUTF8; cases n'.toUTF8
    intro hm
    simp only [ByteArray.mk.injEq]
    exact Array.ext' hm
  exact String.toByteArray_inj.mp hb

/-! ## Values -/

theorem flag_inj {a b : Bool} (h : (if a then 1 else 0) = (if b then 1 else 0 : Nat)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem constKey_inj (L : A.Lawful) : ∀ (a b : Const), constKey A a = constKey A b → a = b
  | .int v w s z, .int v' w' s' z', h => by
    have := (spine_inj L h).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨hp, hn, hw, hs, hz⟩ := this
    have hp' := L.atom_inj hp
    have hn' := L.atom_inj hn
    rw [show v = v' by omega, L.atom_inj hw, flag_inj (L.atom_inj hs), flag_inj (L.atom_inj hz)]
  | .bool _, .bool _, h => by
    have := (spine_inj L h).2
    simp only [List.cons.injEq, and_true] at this
    rw [flag_inj (L.atom_inj this)]
  | .char _, .char _, h => by
    have := (spine_inj L h).2
    simp only [List.cons.injEq, and_true] at this
    rw [L.atom_inj this]
  | .unit, .unit, _ => rfl
  | .str _, .str _, h => by
    have := (spine_inj L h).2
    simp only [List.cons.injEq, and_true] at this
    rw [path_inj L this]
  | .int .., .bool _, h | .int .., .char _, h | .int .., .unit, h | .int .., .str _, h
  | .bool _, .int .., h | .bool _, .char _, h | .bool _, .unit, h | .bool _, .str _, h
  | .char _, .int .., h | .char _, .bool _, h | .char _, .unit, h | .char _, .str _, h
  | .unit, .int .., h | .unit, .bool _, h | .unit, .char _, h | .unit, .str _, h
  | .str _, .int .., h | .str _, .bool _, h | .str _, .char _, h | .str _, .unit, h =>
    absurd (spine_inj L h).1 (by decide)

theorem dataKeys_cons {x : Datum} {xs : List Datum} {ks : List α} :
    dataKeys A (x :: xs) = some ks ↔
      ∃ k ks', dataKey A x = some k ∧ dataKeys A xs = some ks' ∧ ks = k :: ks' := by
  simp only [dataKeys]
  cases dataKey A x <;> cases dataKeys A xs <;> simp [eq_comm]

mutual
/-- Values with one key are one value. -/
theorem dataKey_inj (L : A.Lawful) :
    ∀ (a b : Datum) (k : α), dataKey A a = some k → dataKey A b = some k → a = b
  | .const c, b, k, ha, hb => by
    simp only [dataKey, Option.some.injEq] at ha; subst ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case const c' =>
      have := (spine_inj L hb).2
      simp only [List.cons.injEq, and_true] at this
      rw [constKey_inj L _ _ this]
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .fields xs, b, k, ha, hb => by
    simp only [dataKey, Option.map_eq_some_iff] at ha; obtain ⟨ks, hx, rfl⟩ := ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case fields ys =>
      obtain ⟨ks', hy, e⟩ := hb
      rw [dataKeys_inj L xs ys ks hx ((spine_inj L e).2 ▸ hy)]
    case const => exact absurd (spine_inj L hb).1 (by decide)
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .variant v xs, b, k, ha, hb => by
    simp only [dataKey, Option.map_eq_some_iff] at ha; obtain ⟨ks, hx, rfl⟩ := ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case variant w ys =>
      obtain ⟨ks', hy, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq] at this
      obtain ⟨hv, hk⟩ := this
      rw [path_inj L hv, dataKeys_inj L xs ys ks hx (hk ▸ hy)]
    case const => exact absurd (spine_inj L hb).1 (by decide)
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .array xs, b, k, ha, hb => by
    simp only [dataKey, Option.map_eq_some_iff] at ha; obtain ⟨ks, hx, rfl⟩ := ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case array ys =>
      obtain ⟨ks', hy, e⟩ := hb
      rw [dataKeys_inj L xs ys ks hx ((spine_inj L e).2 ▸ hy)]
    case const => exact absurd (spine_inj L hb).1 (by decide)
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .repeated x, b, k, ha, hb => by
    simp only [dataKey, Option.map_eq_some_iff] at ha; obtain ⟨k1, hx, rfl⟩ := ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case repeated y =>
      obtain ⟨k2, hy, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      rw [dataKey_inj L x y k1 hx (this ▸ hy)]
    case const => exact absurd (spine_inj L hb).1 (by decide)
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .handle x, b, k, ha, hb => by
    simp only [dataKey, Option.map_eq_some_iff] at ha; obtain ⟨k1, hx, rfl⟩ := ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case handle y =>
      obtain ⟨k2, hy, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      rw [dataKey_inj L x y k1 hx (this ▸ hy)]
    case const => exact absurd (spine_inj L hb).1 (by decide)
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .slice n x, b, k, ha, hb => by
    simp only [dataKey, Option.map_eq_some_iff] at ha; obtain ⟨k1, hx, rfl⟩ := ha
    cases b <;> simp only [dataKey, Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hb
    case slice m y =>
      obtain ⟨k2, hy, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨hn, hk⟩ := this
      rw [L.atom_inj hn, dataKey_inj L x y k1 hx (hk ▸ hy)]
    case const => exact absurd (spine_inj L hb).1 (by decide)
    all_goals obtain ⟨_, _, hb⟩ := hb; exact absurd (spine_inj L hb).1 (by decide)
  | .address _, _, _, ha, _ | .within .., _, _, ha, _ => by simp [dataKey] at ha

theorem dataKeys_inj (L : A.Lawful) : ∀ (as bs : List Datum) (ks : List α),
    dataKeys A as = some ks → dataKeys A bs = some ks → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, ks, ha, hb => by
    simp only [dataKeys, Option.some.injEq] at ha; subst ha
    obtain ⟨_, _, _, _, h⟩ := dataKeys_cons.mp hb
    cases h
  | _ :: _, [], ks, ha, hb => by
    simp only [dataKeys, Option.some.injEq] at hb; subst hb
    obtain ⟨_, _, _, _, h⟩ := dataKeys_cons.mp ha
    cases h
  | a :: as, b :: bs, ks, ha, hb => by
    obtain ⟨k1, ks1, e1, e2, rfl⟩ := dataKeys_cons.mp ha
    obtain ⟨k2, ks2, f1, f2, h⟩ := dataKeys_cons.mp hb
    simp only [List.cons.injEq] at h
    obtain ⟨hk, hks⟩ := h
    rw [dataKey_inj L a b k1 e1 (hk ▸ f1), dataKeys_inj L as bs ks1 e2 (hks ▸ f2)]
end

/-! ## Injectivity at ground types -/

section
variable {Tm LT : Type}

/-- A ground type's key: no type parameter is asked about. -/
abbrev genc (A : KeyAlg α) : CTy Tm LT → Option α := enc A (fun _ => none)
abbrev gencs (A : KeyAlg α) : List (CTy Tm LT) → Option (List α) := encs A (fun _ => none)

theorem encs_cons {p : String → Option α} {a : CTy Tm LT} {as : List (CTy Tm LT)}
    {ks : List α} :
    encs A p (a :: as) = some ks ↔
      ∃ k ks', enc A p a = some k ∧ encs A p as = some ks' ∧ ks = k :: ks' := by
  simp only [encs]
  cases enc A p a <;> cases encs A p as <;> simp [eq_comm]

/-- The head atom of a type's key (`0` for a type without one). -/
def tag : CTy Tm LT → Nat
  | .named .. => 1 | .int .. => 2 | .bool => 3 | .char => 4 | .float _ => 5
  | .str => 6 | .never => 7 | .ptr _ => 8 | .array .. => 9 | .slice _ => 10
  | .tuple .. => 11 | .const _ => 12 | .static _ => 13 | .value .. => 14 | _ => 0

/-- A ground key is a spine under its type's head. -/
theorem enc_tag {b : CTy Tm LT} {k : α} (h : genc A b = some k) :
    ∃ ps, k = spine A (tag b) ps := by
  match b, h with
  | .named n ts [] _, h =>
    simp only [genc, enc, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨_, rfl⟩
  | .named n ts (_ :: _) _, h => simp [genc, enc] at h
  | .int .., h | .float _, h | .bool, h | .char, h | .str, h | .never, h | .const (.lit _), h =>
    simp only [genc, enc, Option.some.injEq] at h; subst h; exact ⟨_, rfl⟩
  | .ptr _, h | .static _, h | .slice _, h | .array _ (.lit _), h =>
    simp only [genc, enc, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨_, rfl⟩
  | .array _ (.param _), h | .const (.param _), h | .value _ (.param _), h => simp [genc, enc] at h
  | .value t (.data d), h =>
    simp only [genc, enc] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; exact ⟨_, rfl⟩
  | .tuple ts [], h =>
    simp only [genc, enc, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨_, rfl⟩
  | .tuple ts (_ :: _), h => simp [genc, enc] at h
  | .fnPtr .., h | .externFn .., h | .assoc .., h | .param _, h | .logical .., h | .any .., h =>
    simp [genc, enc] at h

theorem enc_head (L : A.Lawful) {b : CTy Tm LT} {hd : Nat} {ps : List α}
    (hb : genc A b = some (spine A hd ps)) : tag b = hd := by
  obtain ⟨ps', e⟩ := enc_tag hb
  exact ((spine_inj L e).1).symm

mutual
/-- A type without the evidence it carries at any place a key reads. -/
def bare : CTy Tm LT → CTy Tm LT
  | .named n ts is _ => .named n (bares ts) is []
  | .ptr t => .ptr (bare t)
  | .static t => .static (bare t)
  | .slice t => .slice (bare t)
  | .array t n => .array (bare t) n
  | .value t a => .value (bare t) a
  | .tuple ts ps => .tuple (bares ts) ps
  | t => t

def bares : List (CTy Tm LT) → List (CTy Tm LT)
  | [] => []
  | t :: ts => bare t :: bares ts
end

mutual
theorem enc_inj (L : A.Lawful) :
    ∀ (a b : CTy Tm LT) (k : α), genc A a = some k → genc A b = some k → bare a = bare b
  | .named n ts [] _, b, k, ha, hb => by
    simp only [genc, enc, Option.map_eq_some_iff] at ha
    obtain ⟨ks, hts, rfl⟩ := ha
    have ht := enc_head L hb
    match b, hb, ht with
    | .named n' ts' [] _, hb, _ =>
      simp only [genc, enc, Option.map_eq_some_iff] at hb
      obtain ⟨ks', hts', e⟩ := hb
      obtain ⟨_, hl⟩ := spine_inj L e
      simp only [List.cons.injEq] at hl
      obtain ⟨hp, hk⟩ := hl
      subst hk
      simp only [bare]; rw [path_inj L hp, encs_inj L ts ts' _ hts hts']
    | .named _ _ (_ :: _) _, hb, _ => simp [genc, enc] at hb
    | .int .., _, ht | .bool, _, ht | .char, _, ht | .float _, _, ht | .str, _, ht
    | .never, _, ht | .ptr _, _, ht | .array .., _, ht | .slice _, _, ht | .tuple .., _, ht
    | .fnPtr .., _, ht | .externFn .., _, ht | .assoc .., _, ht | .param _, _, ht
    | .logical .., _, ht | .any .., _, ht | .value .., _, ht | .const _, _, ht | .static _, _, ht => simp [tag] at ht
  | .named _ _ (_ :: _) _, _, _, ha, _ => by simp [genc, enc] at ha
  | .ptr t, b, k, ha, hb => by
    simp only [genc, enc, Option.map_eq_some_iff] at ha
    obtain ⟨k1, h1, rfl⟩ := ha
    have ht := enc_head L hb
    match b, hb, ht with
    | .ptr t', hb, _ =>
      simp only [genc, enc, Option.map_eq_some_iff] at hb
      obtain ⟨k2, h2, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      subst this
      simp only [bare]; rw [enc_inj L t t' _ h1 h2]
    | .named .., _, ht | .int .., _, ht | .bool, _, ht | .char, _, ht | .float _, _, ht
    | .str, _, ht | .never, _, ht | .array .., _, ht | .slice _, _, ht | .tuple .., _, ht
    | .fnPtr .., _, ht | .externFn .., _, ht | .assoc .., _, ht | .param _, _, ht
    | .logical .., _, ht | .any .., _, ht | .value .., _, ht | .const _, _, ht | .static _, _, ht => simp [tag] at ht
  | .slice t, b, k, ha, hb => by
    simp only [genc, enc, Option.map_eq_some_iff] at ha
    obtain ⟨k1, h1, rfl⟩ := ha
    have ht := enc_head L hb
    match b, hb, ht with
    | .slice t', hb, _ =>
      simp only [genc, enc, Option.map_eq_some_iff] at hb
      obtain ⟨k2, h2, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      subst this
      simp only [bare]; rw [enc_inj L t t' _ h1 h2]
    | .named .., _, ht | .int .., _, ht | .bool, _, ht | .char, _, ht | .float _, _, ht
    | .str, _, ht | .never, _, ht | .array .., _, ht | .ptr _, _, ht | .tuple .., _, ht
    | .fnPtr .., _, ht | .externFn .., _, ht | .assoc .., _, ht | .param _, _, ht
    | .logical .., _, ht | .any .., _, ht | .value .., _, ht | .const _, _, ht | .static _, _, ht => simp [tag] at ht
  | .static t, b, k, ha, hb => by
    simp only [genc, enc, Option.map_eq_some_iff] at ha
    obtain ⟨k1, h1, rfl⟩ := ha
    have ht := enc_head L hb
    match b, hb, ht with
    | .static t', hb, _ =>
      simp only [genc, enc, Option.map_eq_some_iff] at hb
      obtain ⟨k2, h2, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      subst this
      simp only [bare]; rw [enc_inj L t t' _ h1 h2]
    | .named .., _, ht | .int .., _, ht | .bool, _, ht | .char, _, ht | .float _, _, ht
    | .str, _, ht | .never, _, ht | .array .., _, ht | .slice _, _, ht | .ptr _, _, ht | .tuple .., _, ht
    | .fnPtr .., _, ht | .externFn .., _, ht | .assoc .., _, ht | .param _, _, ht
    | .logical .., _, ht | .any .., _, ht | .value .., _, ht | .const _, _, ht => simp [tag] at ht
  | .array t (.lit n), b, k, ha, hb => by
    simp only [genc, enc, Option.map_eq_some_iff] at ha
    obtain ⟨k1, h1, rfl⟩ := ha
    have ht := enc_head L hb
    match b, hb, ht with
    | .array t' (.lit n'), hb, _ =>
      simp only [genc, enc, Option.map_eq_some_iff] at hb
      obtain ⟨k2, h2, e⟩ := hb
      have := (spine_inj L e).2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨hk, hn⟩ := this
      subst hk
      simp only [bare]; rw [L.atom_inj hn, enc_inj L t t' _ h1 h2]
    | .array _ (.param _), hb, _ | .array _ (.named _), hb, _ => simp [genc, enc] at hb
    | .named .., _, ht | .int .., _, ht | .bool, _, ht | .char, _, ht | .float _, _, ht
    | .str, _, ht | .never, _, ht | .slice _, _, ht | .ptr _, _, ht | .tuple .., _, ht
    | .fnPtr .., _, ht | .externFn .., _, ht | .assoc .., _, ht | .param _, _, ht
    | .logical .., _, ht | .any .., _, ht | .value .., _, ht | .const _, _, ht | .static _, _, ht => simp [tag] at ht
  | .array _ (.param _), _, _, ha, _ | .const (.param _), _, _, ha, _
  | .value _ (.param _), _, _, ha, _ | .array _ (.named _), _, _, ha, _
  | .const (.named _), _, _, ha, _ | .value _ (.named _), _, _, ha, _ => by simp [genc, enc] at ha
  | .value t (.data d), b, k, ha, hb => by
    have ht := enc_head L (hd := 14) (b := b) (ps := (enc_tag ha).choose) ((enc_tag ha).choose_spec ▸ hb)
    cases b <;> simp [tag] at ht
    rename_i t' a'
    cases a' with
    | param _ | named _ => simp [genc, enc] at hb
    | data d' =>
      simp only [genc, enc] at ha hb
      split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
      split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
      rename_i k1 d1 h1 e1 _ _ k2 d2 h2 e2
      have := (spine_inj L (ha.trans hb.symm)).2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨hk, hd⟩ := this
      subst hk; subst hd
      simp only [bare]
      rw [enc_inj L t t' _ h1 h2, dataKey_inj L d d' _ e1 e2]
  | .const (.lit n), b, k, ha, hb => by
    simp only [genc, enc, Option.some.injEq] at ha
    subst ha
    have ht := enc_head L hb
    cases b <;> simp [tag] at ht
    rename_i c
    cases c <;> simp only [genc, enc, Option.some.injEq, reduceCtorEq] at hb
    have := (spine_inj L hb).2
    simp only [List.cons.injEq, and_true] at this
    rw [L.atom_inj this]
  | .tuple ts [], b, k, ha, hb => by
    simp only [genc, enc, Option.map_eq_some_iff] at ha
    obtain ⟨ks, hts, rfl⟩ := ha
    have ht := enc_head L hb
    match b, hb, ht with
    | .tuple ts' [], hb, _ =>
      simp only [genc, enc, Option.map_eq_some_iff] at hb
      obtain ⟨ks', hts', e⟩ := hb
      have hk := (spine_inj L e).2
      subst hk
      simp only [bare]; rw [encs_inj L ts ts' _ hts hts']
    | .tuple _ (_ :: _), hb, _ => simp [genc, enc] at hb
    | .named .., _, ht | .int .., _, ht | .bool, _, ht | .char, _, ht | .float _, _, ht
    | .str, _, ht | .never, _, ht | .slice _, _, ht | .ptr _, _, ht | .array .., _, ht
    | .fnPtr .., _, ht | .externFn .., _, ht | .assoc .., _, ht | .param _, _, ht
    | .logical .., _, ht | .any .., _, ht | .value .., _, ht | .const _, _, ht | .static _, _, ht => simp [tag] at ht
  | .tuple _ (_ :: _), _, _, ha, _ => by simp [genc, enc] at ha
  | .int w s z, b, k, ha, hb => by
    simp only [genc, enc, Option.some.injEq] at ha
    subst ha
    have ht := enc_head L hb
    cases b <;> simp [tag] at ht
    rename_i w' s' z'
    simp only [genc, enc, Option.some.injEq] at hb
    have := (spine_inj L hb).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨hw, hs, hz⟩ := this
    have hw' := L.atom_inj hw
    have hs' := L.atom_inj hs
    have hz' := L.atom_inj hz
    subst hw'
    cases s <;> cases z <;> cases s' <;> cases z' <;> simp at hs' hz' ⊢
  | .float w, b, k, ha, hb => by
    simp only [genc, enc, Option.some.injEq] at ha
    subst ha
    have ht := enc_head L hb
    cases b <;> simp [tag] at ht
    simp only [genc, enc, Option.some.injEq] at hb
    have := (spine_inj L hb).2
    simp only [List.cons.injEq, and_true] at this
    rw [L.atom_inj this]
  | .bool, b, k, ha, hb | .char, b, k, ha, hb | .str, b, k, ha, hb | .never, b, k, ha, hb => by
    simp only [genc, enc, Option.some.injEq] at ha
    subst ha
    have ht := enc_head L hb
    cases b <;> simp [tag] at ht <;> rfl
  | .fnPtr .., _, _, ha, _ | .externFn .., _, _, ha, _ | .assoc .., _, _, ha, _
  | .param _, _, _, ha, _ | .logical .., _, _, ha, _ | .any .., _, _, ha, _ => by
    simp [genc, enc] at ha

theorem encs_inj (L : A.Lawful) : ∀ (as bs : List (CTy Tm LT)) (ks : List α),
    gencs A as = some ks → gencs A bs = some ks → bares as = bares bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, ks, ha, hb => by
    simp only [gencs, encs, Option.some.injEq] at ha
    subst ha
    obtain ⟨_, _, _, _, h⟩ := encs_cons.mp hb
    cases h
  | _ :: _, [], ks, ha, hb => by
    simp only [gencs, encs, Option.some.injEq] at hb
    subst hb
    obtain ⟨_, _, _, _, h⟩ := encs_cons.mp ha
    cases h
  | a :: as, b :: bs, ks, ha, hb => by
    obtain ⟨k1, ks1, e1, e2, rfl⟩ := encs_cons.mp ha
    obtain ⟨k2, ks2, f1, f2, h⟩ := encs_cons.mp hb
    simp only [List.cons.injEq] at h
    obtain ⟨hk, hks⟩ := h
    subst hk; subst hks
    simp only [bares]; rw [enc_inj L a b k1 e1 f1, encs_inj L as bs ks1 e2 f2]
end

/-- **Different types have different keys**: two of one key differ at most
in the evidence they carry. -/
theorem key_inj (L : A.Lawful) {a b : CTy Tm LT} {k : α}
    (ha : genc A a = some k) (hb : genc A b = some k) : bare a = bare b :=
  enc_inj L a b k ha hb

mutual
/-- A ground type's key does not depend on `param`. -/
theorem enc_ground (p : String → Option α) :
    ∀ (t : CTy Tm LT) (k : α), genc A t = some k → enc A p t = some k
  | .named n ts [] _, k, h => by
    simp only [genc, enc, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ks, hs, e⟩ := h
    exact ⟨ks, encs_ground p ts ks hs, e⟩
  | .ptr t, k, h | .static t, k, h | .slice t, k, h | .array t (.lit _), k, h => by
    simp only [genc, enc, Option.map_eq_some_iff] at h ⊢
    obtain ⟨k1, h1, e⟩ := h
    exact ⟨k1, enc_ground p t k1 h1, e⟩
  | .tuple ts [], k, h => by
    simp only [genc, enc, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ks, hs, e⟩ := h
    exact ⟨ks, encs_ground p ts ks hs, e⟩
  | .int .., _, h | .float _, _, h | .bool, _, h | .char, _, h | .str, _, h | .never, _, h
  | .const (.lit _), _, h => by
    simpa [genc, enc] using h
  | .value t (.data _), k, h => by
    simp only [genc, enc] at h ⊢
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i h1 h2
    rw [enc_ground p t _ h1, h2]; simp [h]
  | .named _ _ (_ :: _) _, _, h | .array _ (.param _), _, h | .const (.param _), _, h | .value _ (.param _), _, h
  | .tuple _ (_ :: _), _, h
  | .fnPtr .., _, h | .externFn .., _, h | .assoc .., _, h | .param _, _, h | .logical .., _, h
  | .any .., _, h => by simp [genc, enc] at h

theorem encs_ground (p : String → Option α) :
    ∀ (ts : List (CTy Tm LT)) (ks : List α), gencs A ts = some ks → encs A p ts = some ks
  | [], _, h => h
  | t :: ts, ks, h => by
    obtain ⟨k, ks', e1, e2, rfl⟩ := encs_cons.mp h
    exact encs_cons.mpr ⟨k, ks', enc_ground p t k e1, encs_ground p ts ks' e2, rfl⟩
end

end

end Proverb.CoreSpec.TypeKey
