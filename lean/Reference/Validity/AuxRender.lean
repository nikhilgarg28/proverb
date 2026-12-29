import Reference.Validity.AuxSides

/-! Render the resolved part lists as associated types. A simultaneous side stays a single tuple. Only distinct sequential sides use the right-associated Merged constructor. The Holds type has all of its original positions. -/
namespace Reference.Validity.AuxRender
open AuxNormalize AuxLookup AuxTuple AuxSides PermissionType

-- spec: ops.using.needs
def atom (n : Nat) : Ty := .atom (.permission n)

-- spec: ops.using.needs
def pack : List Nat → Ty
  | [n] => atom n
  | ns => .tuple (ns.map atom)

-- spec: ops.using.needs
inductive Packs : List Nat → Ty → Prop where
  | none : Packs [] (.tuple [])
  | one : Packs [n] (.atom (.permission n))
  | tuple : Packs (x :: y :: ns) (.tuple ((x :: y :: ns).map atom))

-- spec: ops.using.needs
theorem packed (ns : List Nat) (t : Ty) : pack ns = t ↔ Packs ns t := by
  constructor
  · rintro rfl
    match ns with
    | [] => exact .none
    | [_] => exact .one
    | _ :: _ :: _ => exact .tuple
  · intro h; cases h <;> rfl

-- spec: ops.using.needs
def sequence : List (List Nat) → Ty
  | [] => .tuple []
  | [xs] => pack xs
  | x :: y :: rest => .merged (pack x) (sequence (y :: rest))

-- spec: ops.using.needs
inductive Sequence : List (List Nat) → Ty → Prop where
  | none : Sequence [] (.tuple [])
  | one : Packs xs t → Sequence [xs] t
  | cons : Packs x a → Sequence (y :: ys) b → Sequence (x :: y :: ys) (.merged a b)

-- spec: ops.using.needs
theorem sound (ss : List (List Nat)) : Sequence ss (sequence ss) := by
  induction ss with
  | nil => exact .none
  | cons x xs ih =>
    cases xs with
    | nil => exact .one ((packed ..).mp rfl)
    | cons => exact .cons ((packed ..).mp rfl) ih

-- spec: ops.using.needs
theorem sequenced (ss : List (List Nat)) (t : Ty) : sequence ss = t ↔ Sequence ss t := by
  constructor
  · rintro rfl; exact sound _
  · intro h
    induction h with
    | none => rfl
    | one p => exact (packed ..).mpr p
    | cons p _ ih => rw [sequence,(packed ..).mpr p,ih]

-- spec: ops.using.needs
def render (p : Parts) : Ty × Ty := (pack p.shared,sequence p.sides)

-- spec: ops.using.needs
def Renders (p : Parts) (ts : Ty × Ty) := Packs p.shared ts.1 ∧ Sequence p.sides ts.2

-- spec: ops.using.needs
theorem rendered (p : Parts) (ts : Ty × Ty) : render p = ts ↔ Renders p ts := by
  simp only [render,Renders,← packed,← sequenced,Prod.ext_iff]

-- spec: ops.using.needs
def stage : Stage Parts (Ty × Ty) Unit where
  check p := .ok (render p)
  valid := Renders
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,rendered]
  errors _ _ := by simp

-- spec: ops.using.needs
def project (t : Tuple) := render (normalize (gather (components t)))

-- spec: ops.using.needs
def Projects (t : Tuple) (ts : Ty × Ty) :=
  ∃ raw out, Collect (components t) raw ∧ AuxNormalize.Valid raw out ∧ Renders out ts

-- spec: ops.using.needs
theorem projected (t : Tuple) (ts : Ty × Ty) : project t = ts ↔ Projects t ts := by
  simp only [Projects,← collected,← normalized,← rendered]
  simp [project]

-- spec: ops.using.needs
def known : Stage Tuple (Ty × Ty) Unit where
  check t := .ok (project t)
  valid := Projects
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,projected]
  errors _ _ := by simp

-- spec: ops.using.needs
def supply (t : Tuple) := AuxTuple.stage t (project t)

-- spec: ops.using.needs
theorem supplied (t : Tuple) (ctx : MergedSide.Frame) (bs : List BorrowSearch.Binding) :
    (supply t).check ctx = .ok bs ↔ ∃ ts, Projects t ts ∧ AuxTuple.Valid t ts ctx bs := by
  rw [Stage.accepts]
  constructor
  · exact fun ok => ⟨_,(projected ..).mp rfl,ok⟩
  · rintro ⟨ts,pr,ok⟩
    rw [← (projected ..).mpr pr] at ok
    exact ok

end Reference.Validity.AuxRender
