import Init

namespace Reference.DependentRewrite

/- A proof field can depend on the value being rewritten. Generalize the
field before eliminating the equality, then apply the original proof in
the reflexive case. -/
private theorem fold {A : Type} {P : A → Prop} {G : (a : A) → P a → Prop}
    {left right : A} (source : P left) (equation : left = right)
    (verified : ∀ h : P right, G right h) : G left source :=
  Eq.rec (motive := fun a _ => (∀ h : P a, G a h) → G left source)
    (fun p => p source) equation verified

private def Snapshot := PSigma (fun count : Nat => PSigma (fun _ : PUnit => count = 42))

private def snapshot (count : Nat) (evidence : count = 42) : Snapshot :=
  ⟨count, ⟨PUnit.unit, evidence⟩⟩

example (a b : Nat) (left : a = 42) (right : b = 42) : snapshot a left = snapshot b right :=
  fold (G := fun n h => snapshot n h = snapshot b right) left left (fun assumed =>
    fold (G := fun n h => snapshot 42 assumed = snapshot n h) right right (fun _ => rfl))

example (a b : Nat) (_left : a = 42) (_right : b = 42) : True := by
  fail_if_success
    have invalid : snapshot a _left = snapshot b _right :=
      fold (G := fun n h => snapshot n h = snapshot b _right) _left _left (fun _ => rfl)
  trivial

end Reference.DependentRewrite
