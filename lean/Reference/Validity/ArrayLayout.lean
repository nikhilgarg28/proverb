import Reference.Validity.ConstForm
import Reference.Validity.Index

/-! A concrete instantiation supplies lengths and the target's largest
isize. At the base of an array spine, another layout judgment supplies
the element's byte extent, alignment and whether any part was too large.
Compute a proof-facing layout even on oversize types. Preserve a separate
failure for the build, including when an outer dimension is zero. -/
namespace Reference.Validity.ArrayLayout

-- spec: mach.value.size types.array
structure Layout where
  bytes : Nat
  align : Nat
  deriving DecidableEq

-- spec: mach.value.size types.array
inductive Shape where
  | base (layout : Layout) (partsFit : Bool)
  | array (length : Nat) (element : Shape)

-- spec: mach.value.size types.array
def extent : Shape → Nat
  | .base t _ => t.bytes
  | .array n t => n * extent t

-- spec: mach.value.size types.array
def alignment : Shape → Nat
  | .base t _ => t.align
  | .array n t => if n * extent t = 0 then 1 else alignment t

variable (limit : Nat)

/-- A bound on the final product alone would incorrectly accept
an empty array whose element type is too large. -/
-- spec: types.arg.const.infer mach.value.size
inductive Fits : Shape → Prop where
  | base : t.bytes ≤ limit → Fits (.base t true)
  | array : Fits t → n * extent t ≤ limit → Fits (.array n t)

-- spec: mach.value.size
structure Result where
  layout : Layout
  builds : Bool
  deriving DecidableEq

-- spec: mach.value.size
def finish (layout : Layout) (partsFit : Bool) : Result :=
  if layout.bytes ≤ limit then ⟨layout, partsFit⟩ else ⟨⟨0,1⟩, false⟩

-- spec: types.arg.const.infer mach.value.size types.array
def compute : Shape → Result
  | .base t good => finish limit t good
  | .array n t =>
    let elem := compute t
    let bytes := n * elem.layout.bytes
    finish limit ⟨bytes, if bytes = 0 then 1 else elem.layout.align⟩ elem.builds

-- spec: mach.value.size types.array
theorem array (n : Nat) (t : Shape) :
    let child := (compute limit t).layout
    let bytes := n * child.bytes
    (compute limit (.array n t)).layout =
      if bytes ≤ limit then ⟨bytes, if bytes = 0 then 1 else child.align⟩ else ⟨0,1⟩ := by
  simp only [compute, finish]; split <;> rfl

/-- The bound in the generic size law is necessary as well as sufficient.
The element size here is the one available to proofs. -/
-- spec: mach.value.size
theorem product_iff (n : Nat) (t : Shape) :
    (compute limit (.array n t)).layout.bytes = n * (compute limit t).layout.bytes ↔
      n * (compute limit t).layout.bytes ≤ limit := by
  rw [array]
  split <;> simp_all <;> omega

-- spec: mach.value.size
theorem bounded (s : Shape) : (compute limit s).layout.bytes ≤ limit := by
  cases s <;> simp only [compute, finish] <;> split <;> simp_all

-- spec: mach.value.size types.arg.const.infer
theorem sound (s : Shape) (built : (compute limit s).builds = true) :
    Fits limit s ∧ (compute limit s).layout = ⟨extent s, alignment s⟩ := by
  induction s with
  | base t ok =>
    simp only [compute, finish] at built ⊢
    split at built <;> rename_i h
    · simp at built
      subst ok
      exact ⟨.base h, by simp [h, extent, alignment]⟩
    · contradiction
  | array n t ih =>
    rw [compute] at built
    simp only [finish] at built
    split at built <;> rename_i fits
    · obtain ⟨sub,eq⟩ := ih built
      simp only [eq] at fits
      exact ⟨.array sub fits, by simp [array, eq, fits, extent, alignment]⟩
    · contradiction

-- spec: mach.value.size types.arg.const.infer
theorem builds (s : Shape) : (compute limit s).builds = true ↔ Fits limit s := by
  constructor
  · exact fun h => (sound limit s h).1
  · intro good
    induction good with
    | base h => simp [compute, finish, h]
    | @array t n _ fits ih =>
      have eq := (sound limit t ih).2
      rw [compute]
      simp [finish, eq, fits, ih]

-- spec: types.arg.const.infer mach.value.size
def build (s : Shape) : Except Unit Layout :=
  let result := compute limit s
  if result.builds then .ok result.layout else .error ()

-- spec: types.arg.const.infer mach.value.size
theorem admitted (s : Shape) (out : Layout) :
    build limit s = .ok out ↔ Fits limit s ∧ out = ⟨extent s, alignment s⟩ := by
  cases ok : (compute limit s).builds with
  | false => simp [build, ← builds, ok]
  | true => simp [build, ← builds, ok, (sound limit s ok).2, eq_comm]

-- spec: types.arg.const.infer mach.value.size
def stage : Stage Shape Layout Unit :=
  Stage.ofDecision (build limit) (fun s out => Fits limit s ∧ out = ⟨extent s, alignment s⟩)
    (admitted limit)

-- spec: types.arg.const.infer mach.value.size
theorem over (n : Nat) (t : Shape) (tooLarge : limit < n * extent t) :
    build limit (.array n t) = .error () := by
  have impossible : ¬ Fits limit (.array n t) := by
    intro h
    cases h with | array _ b => exact Nat.not_le_of_lt tooLarge b
  simp [build, builds, impossible]

-- spec: types.arg.const.infer mach.value.size
theorem nested (n : Nat) (t : Shape) (bad : ¬ Fits limit t) :
    build limit (.array n t) = .error () := by
  have impossible : ¬ Fits limit (.array n t) := by
    intro h; cases h with | array inner _ => exact bad inner
  simp [build, builds, impossible]

-- spec: types.arg.const.infer mach.value.size
theorem boundary (positive : 1 ≤ limit) :
    let byte := Shape.base ⟨1,1⟩ true
    build limit (.array limit byte) = .ok ⟨limit,1⟩ ∧
    compute limit (.array (limit+1) byte) = ⟨⟨0,1⟩, false⟩ ∧
    build limit (.array 0 (.array (limit+1) byte)) = .error () := by
  intro byte
  constructor
  · rw [admitted]
    refine ⟨.array (.base positive) (by simp [byte,extent]), ?_⟩
    simp [alignment, extent, byte]
  · have h : compute limit (.array (limit+1) byte) = ⟨⟨0,1⟩, false⟩ := by
      simp [compute, finish, byte, positive]
    exact ⟨h, nested limit _ _ (by simp [← builds, h])⟩

-- spec: types.array mach.value.size
theorem zero (n : Nat) (t : Shape) (empty : n = 0 ∨ (compute limit t).layout.bytes = 0) :
    (compute limit (.array n t)).layout = ⟨0,1⟩ := by
  have h : n * (compute limit t).layout.bytes = 0 := Nat.mul_eq_zero.mpr empty
  simp [array, h]

/-- The layout seen by a proof uses the *reported* layout of each part,
even if an oversized part would prevent building the program. -/
-- spec: mach.value.size types.array
inductive Calculated : Shape → Layout → Prop where
  | base : b ≤ limit → Calculated (.base ⟨b,a⟩ ok) ⟨b,a⟩
  | baseOverflow : limit < b → Calculated (.base ⟨b,a⟩ ok) ⟨0,1⟩
  | array : Calculated t layout → n * layout.bytes ≤ limit →
      Calculated (.array n t) ⟨n * layout.bytes, if n * layout.bytes = 0 then 1 else layout.align⟩
  | arrayOverflow : Calculated t layout → limit < n * layout.bytes →
      Calculated (.array n t) ⟨0,1⟩

-- spec: mach.value.size types.array
theorem calculated (s : Shape) (out : Layout) :
    (compute limit s).layout = out ↔ Calculated limit s out := by
  constructor
  · rintro rfl
    induction s with
    | base t ok =>
      rcases t with ⟨b,a⟩
      by_cases fit : b ≤ limit
      · simpa [compute, finish, fit] using (Calculated.base (a := a) (ok := ok) fit)
      · simpa [compute, finish, fit] using
          (Calculated.baseOverflow (a := a) (ok := ok) (Nat.lt_of_not_le fit))
    | array n t ih =>
      rw [array]
      split <;> rename_i h
      · exact .array ih h
      · exact .arrayOverflow ih (Nat.lt_of_not_le h)
  · intro h
    induction h with
    | base h => simp [compute, finish, h]
    | baseOverflow h => simp [compute, finish, Nat.not_le_of_lt h]
    | array _ h ih => simp [array, ih, h]
    | arrayOverflow _ h ih => simp [array, ih, Nat.not_le_of_lt h]

-- spec: types.array mach.value.size
inductive Use where
  | proof | runtime | borrow | pointer | definedExtern

-- spec: types.array mach.value.size
def Allowed (use : Use) (s : Shape) (out : Layout) : Prop :=
  match use with
  | .proof => Calculated limit s out
  | .definedExtern => False
  | .runtime | .borrow | .pointer => Fits limit s ∧ out = ⟨extent s, alignment s⟩

/-- The observation requested is the layout of the array itself, even
when the only run-time occurrence is the referent of a pointer. -/
-- spec: types.array mach.value.size
def request (use : Use) (n : Nat) (elem : Shape) : Except Unit Layout :=
  match use with
  | .proof => .ok (compute limit (.array n elem)).layout
  | .definedExtern => .error ()
  | .runtime | .borrow | .pointer => build limit (.array n elem)

-- spec: types.array mach.value.size
theorem request_iff (use : Use) (n : Nat) (elem : Shape) (out : Layout) :
    request limit use n elem = .ok out ↔ Allowed limit use (.array n elem) out := by
  cases use <;> simp [request, Allowed, admitted, calculated]

-- spec: types.array mach.value.size
def arrayStage (use : Use) (n : Nat) : Stage Shape Layout Unit :=
  Stage.ofDecision (request limit use n) (fun t => Allowed limit use (.array n t))
    (request_iff limit use n)

-- spec: types.array trust.abi.values
theorem extern_rejected (n : Nat) (elem : Shape) :
    request limit .definedExtern n elem = .error () := rfl

/-- The mathematical value has exactly n positions. A value does not
carry a separate length that a later update can change. -/
-- spec: types.array
abbrev Value (T : Type) (n : Nat) := Fin n → T

-- spec: types.array
def materialize {T : Type} {n : Nat} (x : Value T n) : List T := List.ofFn x

-- spec: types.array
theorem fixed {T : Type} (n : Nat) (xs : List T) :
    (∃ x : Value T n, materialize x = xs) ↔ xs.length = n := by
  constructor
  · rintro ⟨x,rfl⟩; simp [materialize]
  · rintro rfl
    exact ⟨fun i => xs[i], by simp [materialize]⟩

open Proverb.CoreSpec Proverb.CoreSpec.Run

-- spec: types.array core.check.len
theorem observed_length (t : Kernel.Ty) (n : Nat) (l : Loc) (heap : Heap) :
    lengthOf (.at l (.array t (.lit n)) none) heap = .ok ([.int n], heap) :=
  Index.length Index.Sequence.array l heap

open ConstForm

-- spec: types.array types.arg.const
theorem constant_length :
    check ⟨.length,true,[],.usize,.compound (.name 0) .literal⟩ =
      .ok (.compound (.name 0) .literal) ∧
    31 < (16 : Nat) * 2 := ⟨rfl, by decide⟩

-- spec: types.array types.arg.const
theorem wrong_length : check ⟨.length,true,[],.other 32,.name 0⟩ = .error () := rfl

-- spec: types.array types.arg.const
theorem page (header body : Nat) :
    check ⟨.length,true,[],.usize,.name header⟩ = .ok (.name header) ∧
    check ⟨.length,true,[],.usize,.name body⟩ = .ok (.name body) ∧
    16 + ((4096 : Nat) - 16) = 4096 := ⟨rfl,rfl,rfl⟩

end Reference.Validity.ArrayLayout
