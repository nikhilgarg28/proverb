import Reference.Validity.JoinLoop

/-! Infer symbols for an open local by navigating its shape. Only a
whole component gets a content variable. Deeper reads of a whole
component are ordinary projections, not more open components. -/
namespace Reference.Validity.JoinPiece
open ArrivalShape VersionPath JoinHead

-- spec: core.check.join
def node (s : Shape) : List Nat → Option Shape
  | [] => some s
  | i::path =>
    match s with
    | .opened fs => fs[i]?.bind fun child => node child path
    | _ => none

-- spec: core.check.join
inductive At : Shape → List Nat → Shape → Prop where
  | root : At s [] s
  | inside : fs[i]? = some child → At child path t → At (.opened fs) (i::path) t

-- spec: core.check.join
theorem at_path (s t : Shape) (path : List Nat) :
    node s path = some t ↔ At s path t := by
  constructor
  · induction path generalizing s with
    | nil => intro eq; cases eq; exact .root
    | cons i path ih =>
      cases s with
      | moved | whole => intro eq; cases eq
      | opened fs =>
        simp only [node,Option.bind_eq_some_iff]
        rintro ⟨child,m,ok⟩; exact .inside m (ih child ok)
  · intro h; induction h with
    | root => rfl
    | inside m _ ih => simp only [node,m,Option.bind_some,ih]

-- spec: core.check.join
structure Name where
  place : Place
  snapshot : Nat
  deriving DecidableEq

-- spec: core.check.join
def fresh (l : Layout) (s : Shape) (p : Place) : Option Name :=
  match node s p.path,l.snapshot p with
  | some .whole,some ty => some ⟨p,ty⟩
  | _,_ => none

-- spec: core.check.join
theorem component (l : Layout) (s : Shape) (p : Place) (v : Name) :
    fresh l s p = some v ↔ At s p.path .whole ∧ l.snapshot p = some v.snapshot ∧ v.place = p := by
  rw [fresh,← at_path]
  rcases v with ⟨r,n⟩
  cases node s p.path with
  | none => simp
  | some shape => cases shape <;> cases l.snapshot p <;> simp [eq_comm,and_comm]

-- spec: core.check.join
theorem distinct (l : Layout) (s : Shape) (a : fresh l s p = some x)
    (b : fresh l s q = some y) (different : p ≠ q) : x ≠ y := by
  rintro rfl
  exact different (((component ..).mp a).2.2.symm.trans ((component ..).mp b).2.2)

-- spec: core.check.join
theorem arbitrary (l : Layout) (s : Shape) (a : fresh l s p = some x)
    (valuation : Place → JoinFrame.Term) :
    ∃ f : Name → JoinFrame.Term, f x = valuation p ∧
      ∀ q y, fresh l s q = some y → f y = valuation q :=
  ⟨fun y => valuation y.place,congrArg valuation ((component ..).mp a).2.2,
    fun _ _ m => congrArg valuation ((component ..).mp m).2.2⟩

-- spec: core.check.join
theorem no_old {p : Place} (l : Layout) (s : Shape) (h : At s p.path .moved) :
    fresh l s p = none := by
  rw [fresh,(at_path ..).mpr h]

end Reference.Validity.JoinPiece
