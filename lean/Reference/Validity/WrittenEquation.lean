import Reference.Validity.WrittenCheck

/-! Equational evidence for conversion. An equation leaf references
the checked instance on the receipt. The derivation records all such
premises, including their argument versions, in traversal order. It
never treats an arbitrary equality between terms as a definition. -/
namespace Reference.Validity.WrittenEquation
open EquationPattern OpeningRecord SignatureCall SignatureTree WrittenEquality WrittenCheck
open PublishedOpening (expand Fragment)

-- spec: logic.unfold.open logic.unfold.scope
inductive Script where
  | refl (e : Expr)
  | instanceOf (r : Receipt)
  | congr (fn arg : Script)
  | sym (proof : Script)
  | trans (first second : Script)

-- spec: logic.unfold.open logic.unfold.scope
inductive Derives : Script → Expr → Expr → List Receipt → Prop where
  | refl : Derives (.refl x) x x []
  | equation : Derives (.instanceOf o) o.equation.left o.equation.right [o]
  | congr : Derives p f g os → Derives q x y rs →
      Derives (.congr p q) (.app f x) (.app g y) (os ++ rs)
  | sym : Derives p x y os → Derives (.sym p) y x os
  | trans : Derives p x y os → Derives q y z rs → Derives (.trans p q) x z (os ++ rs)

-- spec: logic.unfold.open logic.unfold.scope
def equations : Script → List Receipt
  | .refl _ => []
  | .instanceOf o => [o]
  | .congr p q | .trans p q => equations p ++ equations q
  | .sym p => equations p

-- spec: logic.unfold.open logic.unfold.scope
theorem leaves (p : Script) (x y : Expr) (os : List Receipt) (h : Derives p x y os) :
    equations p = os := by
  induction h with
  | refl | equation => rfl
  | sym _ ih => exact ih
  | congr _ _ l r | trans _ _ l r => simp only [equations,l,r]

-- spec: logic.unfold.open logic.unfold.scope
def build (f : Frame) : Term → Script
  | .plain e => .refl e
  | .app x y => .congr (build f x) (build f y)
  | .opening s t =>
    match check f (.opening s t) with
    | .ok (.opened o _) => .trans (build f t) (.instanceOf o)
    | _ => .refl (strip t)

-- spec: logic.unfold.open logic.unfold.scope
theorem built (f : Frame) (t : Term) (a : Fragment) (ok : Checked f t a) :
    Derives (build f t) (strip t) (expand a).1 (expand a).2 := by
  induction ok with
  | plain => exact .refl
  | app _ _ l r => exact .congr l r
  | @opening t frag e os s o inner exp opening ih =>
    have eq := (checked ..).mpr (Checked.opening inner exp opening)
    have same := (SignatureCall.application _ _ _ _ ((opened ..).mpr opening)).1
    rw [(PublishedOpening.expanded ..).mpr exp] at ih
    dsimp only at ih
    rw [← same] at ih
    rw [build,eq]
    exact .trans ih .equation

-- spec: logic.unfold.open logic.unfold.scope
def side (f : Frame) (s : Source) := build (contextAt f s) (term s)

-- spec: logic.unfold.open logic.unfold.scope
def bridge (f : Frame) (p : Pair) : Script := .trans (.sym (side f p.actual)) (side f p.expected)

-- spec: logic.unfold.open logic.unfold.scope
def receipts (m : Match) := (expand m.left).2 ++ (expand m.right).2

-- spec: logic.unfold.open logic.unfold.scope
theorem connects (f : Frame) (p : Pair) (m : Match) (ok : WrittenCheck.Valid f p m) :
    Derives (bridge f p) (expand m.left).1 (expand m.right).1 (receipts m) := by
  obtain ⟨l,r,a,b⟩ := ok
  have first := built _ _ _ l
  have second := built _ _ _ r
  rw [(stripped ..).mpr a] at first
  rw [(stripped ..).mpr b] at second
  exact .trans (.sym first) second

-- spec: logic.unfold.open logic.unfold.scope logic.unfold.dependencies
theorem exact_sites (f : Frame) (p : Pair) (m : Match) (ok : verify f p = .ok m) :
    (equations (bridge f p)).map Receipt.id =
      (sites (term p.actual) ++ sites (term p.expected)).map Site.id := by
  have h := (accepted ..).mp ok
  rw [leaves _ _ _ _ (connects _ _ _ h),receipts,List.map_append,List.map_append,
    once _ _ _ h.1,once _ _ _ h.2.1]

-- spec: logic.unfold.open logic.unfold.scope
theorem closed (f : Frame) (p : Pair) (m : Match) (ok : verify f p = .ok m)
    (left : sites (term p.actual) = []) (right : sites (term p.expected) = []) :
    (expand m.left).1 = (expand m.right).1 ∧ equations (bridge f p) = [] := by
  have h := (accepted ..).mp ok
  obtain ⟨a,b⟩ := h.2.2
  rw [leaves _ _ _ _ (connects _ _ _ h),receipts,
    ordinary _ left ((checked ..).mpr h.1),ordinary _ right ((checked ..).mpr h.2.1),
    (stripped ..).mpr a,(stripped ..).mpr b]
  exact ⟨rfl,rfl⟩

end Reference.Validity.WrittenEquation
