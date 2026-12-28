import Reference.Validity.OrderScan

/-! Slice and array comparison share a lexicographic order on sequence
models. The order on two cons cells compares the tails only on a tie.
The runtime scan instead visits pairs of components, with a delayed
length comparison for the end of the common prefix. -/
namespace Reference.Validity.SequenceOrder
open Reference.Validity.EquivalenceLibrary Structural StructuralLibrary
  ModelOrder OrderRelation OrderScan

variable {M R S : Type} {p r : M → M → Prop}

-- spec: gen.std.ordering gen.std.logical
def le (p : M → M → Prop) : List M → List M → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: xs, b :: ys => p a b ∧ (p b a → le p xs ys)

-- spec: gen.std.ordering gen.std.logical
theorem transitive (h : Weak r p) (xs ys zs : List M)
    (xy : le p xs ys) (yz : le p ys zs) : le p xs zs := by
  induction xs generalizing ys zs with
  | nil => exact True.intro
  | cons x xs ih =>
    cases ys with
    | nil => cases xy
    | cons y ys =>
      cases zs with
      | nil => cases yz
      | cons z zs =>
        exact ⟨h.transitive _ _ _ xy.1 yz.1, fun zx =>
          ih ys zs (xy.2 (h.transitive _ _ _ yz.1 zx)) (yz.2 (h.transitive _ _ _ zx xy.1))⟩

-- spec: gen.std.ordering gen.std.logical gen.std.equality
theorem tie (h : Weak r p) (xs ys : List M) :
    le p xs ys ∧ le p ys xs ↔ Elements r xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true ⟨True.intro,True.intro⟩ .nil
    | cons => exact iff_of_false (fun h => h.2) (fun h => nomatch h)
  | cons x xs ih =>
    cases ys with
    | nil => exact iff_of_false (fun h => h.1) (fun h => nomatch h)
    | cons y ys =>
      constructor
      · rintro ⟨xy,yx⟩
        exact .cons ((h.tie ..).mp ⟨xy.1,yx.1⟩) ((ih ys).mp ⟨xy.2 yx.1,yx.2 xy.1⟩)
      · intro eq
        cases eq with
        | cons first rest =>
          obtain ⟨xy,yx⟩ := (h.tie ..).mpr first
          exact ⟨⟨xy,fun _ => ((ih ys).mpr rest).1⟩,⟨yx,fun _ => ((ih ys).mpr rest).2⟩⟩

-- spec: gen.std.ordering gen.std.logical
theorem comparable (h : Total r p) (xs ys : List M) : le p xs ys ∨ le p ys xs := by
  induction xs generalizing ys with
  | nil => exact .inl True.intro
  | cons x xs ih =>
    cases ys with
    | nil => exact .inr True.intro
    | cons y ys =>
      cases h.le_decidable x y with
      | inr no => exact .inr ⟨(h.total ..).resolve_left no,fun eq => (no eq).elim⟩
      | inl xy =>
        cases h.le_decidable y x with
        | inr no => exact .inl ⟨xy,fun eq => (no eq).elim⟩
        | inl yx =>
          cases ih ys with
          | inl a => exact .inl ⟨xy,fun _ => a⟩
          | inr a => exact .inr ⟨yx,fun _ => a⟩

-- spec: gen.std.ordering gen.std.logical
theorem cases_le (dec : Cases p) : Cases (le p) := by
  intro xs ys
  induction xs generalizing ys with
  | nil => exact .inl True.intro
  | cons x xs ih =>
    cases ys with
    | nil => exact .inr id
    | cons y ys =>
      cases dec x y with
      | inr no => exact .inr (fun h => no h.1)
      | inl xy =>
        cases dec y x with
        | inr no => exact .inl ⟨xy,fun h => (no h).elim⟩
        | inl yx =>
          cases ih ys with
          | inl yes => exact .inl ⟨xy,fun _ => yes⟩
          | inr no => exact .inr (fun h => no (h.2 yx))

variable {v : View R S M} {g : Grade} (m : Method v g)

-- spec: gen.std.ordering gen.std.logical
theorem laws : Laws (Elements v.rel) (le m.le) g := by
  have base : Weak (Elements v.rel) (le m.le) :=
    ⟨Equality.elements_partial v (weak m).toPartialLaws, transitive (weak m),tie (weak m)⟩
  cases g with
  | partialOrd => exact base
  | ord =>
    have law : Total v.rel m.le := m.laws
    exact extend base (comparable law) (cases_le law.le_decidable)

-- spec: gen.std.ordering
def probes (cmp : R → R → Option Ordering) : List R → List R → List Probe
  | a :: xs, b :: ys => (fun _ => cmp a b) :: probes cmp xs ys
  | _, _ => []

-- spec: gen.std.ordering
theorem common (cmp : R → R → Option Ordering) (xs ys : List R) :
    (probes cmp xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys <;> cases ys <;> simp_all [probes] <;> omega

-- spec: gen.std.ordering
def lengths (a b : Nat) : Option Ordering :=
  if a < b then some .lt else if b < a then some .gt else some .eq

-- spec: gen.std.ordering
def run (cmp : R → R → Option Ordering) (xs ys : List R) : Option Ordering :=
  finish (scan (probes cmp xs ys)).direction (fun _ => lengths xs.length ys.length)

-- spec: gen.std.ordering
theorem by_length (cmp : R → R → Option Ordering) (xs ys : List R)
    (ties : ∀ f ∈ probes cmp xs ys, f () = some .eq) :
    run cmp xs ys = lengths xs.length ys.length ∧
    (scan (probes cmp xs ys)).count = min xs.length ys.length ∧
    (run cmp xs ys = some .lt ↔ xs.length < ys.length) ∧
    (run cmp xs ys = some .gt ↔ ys.length < xs.length) ∧
    (run cmp xs ys = some .eq ↔ xs.length = ys.length) := by
  have tie := (tied ..).mpr ties
  have yes : run cmp xs ys = lengths xs.length ys.length := by simp [run,finish,tie]
  refine ⟨yes,(exhausted _ tie).trans (common ..),?_⟩
  rw [yes]
  unfold lengths
  split
  · simp; omega
  · split <;> simp <;> omega

-- spec: gen.std.ordering
theorem step (cmp : R → R → Option Ordering) (a b : R) (xs ys : List R) :
    run cmp (a::xs) (b::ys) = finish (cmp a b) (fun _ => run cmp xs ys) := by
  by_cases h : cmp a b = some .eq <;> simp [run,probes,scan,h,bump,finish,lengths]

-- spec: gen.std.ordering gen.std
theorem agreement (xs ys : List R) :
    DescribesResult (le m.le) ((xs.map v.snap).map v.model) ((ys.map v.snap).map v.model)
      (run m.cmp xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨True.intro,True.intro⟩
    | cons => exact ⟨True.intro,id⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨True.intro,id⟩
    | cons y ys =>
      rw [step]
      have joint := combines (last := fun _ => run m.cmp xs ys) (m.agrees x y) (ih ys)
      generalize finish (m.cmp x y) (fun _ => run m.cmp xs ys) = d at joint ⊢
      cases d with
      | none => exact joint
      | some d => cases d <;> exact joint

-- spec: gen.std.ordering gen.std
def method (bound : Nat → Prop) : Method (sequence v bound) g where
  le := le m.le
  cmp a b := run m.cmp a.val b.val
  parent := Equality.sequence_needs v g.parent bound m.parent
  laws := laws m
  agrees a b := agreement m a.val b.val

end Reference.Validity.SequenceOrder
