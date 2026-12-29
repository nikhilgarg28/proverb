import Reference.Validity.WrittenEquation

/-! Two uses of the same equality derivation. A transparent kernel can
use conversion given definitional equality of the checked instances.
With sealed bodies each leaf needs a local equation proof. In either
case the relation used below must be a congruence. -/
namespace Reference.Validity.WrittenEvidence
open EquationPattern OpeningRecord SignatureCall SignatureTree WrittenEquality WrittenCheck WrittenEquation
open PublishedOpening (expand Fragment)

-- spec: logic.unfold.scope logic.unfold.open
structure Congruence (R : Expr → Expr → Prop) : Prop where
  refl : ∀ x, R x x
  sym : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  app : ∀ {a b x y}, R a b → R x y → R (.app a x) (.app b y)

-- spec: logic.unfold.scope logic.unfold.open
theorem sound (R : Expr → Expr → Prop) (laws : Congruence R)
    (proof : Script) (x y : Expr) (os : List Receipt) (path : Derives proof x y os)
    (checkedEq : ∀ o ∈ os, R o.equation.left o.equation.right) : R x y := by
  induction path with
  | refl => exact laws.refl _
  | equation => exact checkedEq _ (.head _)
  | sym _ ih => exact laws.sym (ih checkedEq)
  | trans _ _ l r =>
    exact laws.trans (l fun o mem => checkedEq o (List.mem_append_left _ mem))
      (r fun o mem => checkedEq o (List.mem_append_right _ mem))
  | congr _ _ l r =>
    exact laws.app (l fun o mem => checkedEq o (List.mem_append_left _ mem))
      (r fun o mem => checkedEq o (List.mem_append_right _ mem))

-- spec: logic.unfold.scope logic.unfold.open
def Licensed (f : Frame) (t : Term) (o : Receipt) :=
  ∃ s ∈ sites t, SignatureCall.Valid f s o.equation.left o

-- spec: logic.unfold.scope logic.unfold.open
theorem licensed (f : Frame) (t : Term) (a : Fragment) (ok : Checked f t a) :
    ∀ o ∈ (expand a).2, Licensed f t o := by
  induction ok with
  | plain => simp [expand]
  | app _ _ l r =>
    intro o mem
    rcases List.mem_append.mp mem with x|y
    · obtain ⟨s,h,good⟩ := l o x
      exact ⟨s,List.mem_append_left _ h,good⟩
    · obtain ⟨s,h,good⟩ := r o y
      exact ⟨s,List.mem_append_right _ h,good⟩
  | @opening t a e os s k _ ex yes ih =>
    rw [(PublishedOpening.expanded ..).mpr ex] at ih
    intro o mem
    rcases List.mem_append.mp mem with earlier|last
    · obtain ⟨u,h,good⟩ := ih o earlier
      exact ⟨u,List.mem_append_left _ h,good⟩
    · cases List.mem_singleton.mp last
      exact ⟨s,List.mem_append_right _ (.head _),by
        rw [(SignatureCall.application _ _ _ _ ((opened ..).mpr yes)).1]; exact yes⟩

-- spec: logic.unfold.scope logic.unfold.open
def Permitted (f : Frame) (p : Pair) (o : Receipt) :=
  Licensed (contextAt f p.actual) (term p.actual) o ∨
  Licensed (contextAt f p.expected) (term p.expected) o

-- spec: logic.unfold.scope logic.unfold.open
theorem members (f : Frame) (p : Pair) (m : Match) (ok : WrittenCheck.Valid f p m) :
    ∀ o ∈ receipts m, Permitted f p o := by
  intro o mem
  rcases List.mem_append.mp mem with left|right
  · exact .inl (licensed _ _ _ ok.1 o left)
  · exact .inr (licensed _ _ _ ok.2.1 o right)

-- spec: logic.unfold.scope logic.unfold.open
theorem kernel (f : Frame) (p : Pair) (m : Match) (ok : verify f p = .ok m)
    (R : Expr → Expr → Prop) (laws : Congruence R)
    (supplied : ∀ o, Permitted f p o → R o.equation.left o.equation.right) :
    R (expand m.left).1 (expand m.right).1 := by
  have valid := (accepted ..).mp ok
  exact sound R laws _ _ _ _ (connects _ _ _ valid)
    (fun o h => supplied o (members _ _ _ valid o h))

-- spec: logic.unfold.scope logic.unfold.open
theorem transport (f : Frame) (p : Pair) (m : Match) (ok : verify f p = .ok m)
    (V : Type) (denote : Expr → V) (holds : V → Prop)
    (app : ∀ a b x y, denote a = denote b → denote x = denote y →
      denote (.app a x) = denote (.app b y))
    (facts : ∀ o, Permitted f p o → denote o.equation.left = denote o.equation.right) :
    holds (denote (expand m.left).1) ↔ holds (denote (expand m.right).1) := by
  have eq := kernel _ _ _ ok (fun x y => denote x = denote y)
    ⟨fun _ => rfl,Eq.symm,Eq.trans,fun {_ _ _ _} => app _ _ _ _⟩ facts
  exact iff_of_eq (congrArg holds eq)

end Reference.Validity.WrittenEvidence
