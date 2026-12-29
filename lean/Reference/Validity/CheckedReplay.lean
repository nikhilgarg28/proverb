import Reference.Validity.CheckedBody

/-! Reconstruct the opening from the resolved application and current
checked source. Version equality alone cannot justify an equation.
This verifies origin. Access and ordinary application obligations are
checked separately at the point of use. -/
namespace Reference.Validity.CheckedReplay
open CheckedBody EquationPattern
open OpeningRecord (Receipt)

-- spec: logic.unfold.checked
def Derived (p : Rules) (d : Declaration) (o : Receipt) :=
  ∃ b, CheckedBody.Valid p d b ∧ o.id = d.key ∧ o.version = b.version ∧
    ∃ a : Args b.arity, fill a (head b.arity d.key) = o.equation.left ∧
      fill a b.rhs = o.equation.right

-- spec: logic.unfold.checked
def replay (p : Rules) (d : Declaration) (o : Receipt) :=
  match release p d with
  | .error _ => false
  | .ok b => decide (o.id = d.key) && decide (o.version = b.version) &&
      (solve (head b.arity d.key) o.equation.left).any fun a =>
        decide (fill a b.rhs = o.equation.right)

-- spec: logic.unfold.checked
theorem replayed (p : Rules) (d : Declaration) (o : Receipt) :
    replay p d o = true ↔ Derived p d o := by
  simp only [replay,Derived,← accepted]
  cases release p d with
  | error => simp
  | ok b =>
    simp only [Except.ok.injEq,exists_eq_left',Bool.and_eq_true,
      decide_eq_true_eq,Option.any_eq_true,solved,and_iff_right (full _),and_assoc]

-- spec: logic.unfold.checked
theorem unique (p : Rules) (d : Declaration) (o u : Receipt)
    (old : Derived p d o) (new : Derived p d u)
    (same : o.equation.left = u.equation.left) : o = u := by
  obtain ⟨b,ok,id,v,a,l,r⟩ := old
  obtain ⟨b',ok',id',v',a',l',r'⟩ := new
  have eq : b = b' := (CheckedBody.stage p).unique ok ok'
  cases eq
  have args := EquationPattern.unique _ a a' (full _) (l.trans (same.trans l'.symm))
  cases args
  rcases o with ⟨_,_,_,_⟩
  rcases u with ⟨_,_,_,_⟩
  simp only at id v l r id' v' l' r'
  rw [id,id',v,v',← l,← l',← r,← r']

-- spec: logic.unfold.checked logic.unfold.generic
theorem generic (p : Rules) (table : Nat → Declaration) (q : GenericAccess.Call)
    (whereAt : BodySite.Place) (mode : GenericAccess.Build) (o : Receipt)
    (checked : ∀ c ∈ q.candidates, ∀ i, c.checked = some i →
      release p (table c.key) = .ok i.code ∧ (table c.key).key = c.key)
    (ok : GenericAccess.check whereAt mode q = .ok o) :
    replay p (table o.id) o = true := by
  obtain ⟨_,_,c,_,_,one,_,⟨_,i,_,body,_,rfl⟩,_,_,id,v,l,r⟩ :=
    (GenericAccess.accepted ..).mp ok
  obtain ⟨valid,key⟩ := checked c (by rw [one]; exact .head _) i body
  change o.id = c.key at id
  rw [id,replayed]
  refine ⟨i.code,(accepted ..).mp valid,id.trans key.symm,v,i.args,?_,r.symm⟩
  rw [key]; exact l.symm

end Reference.Validity.CheckedReplay
