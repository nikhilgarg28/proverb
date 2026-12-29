import Reference.Validity.PartHistory
import Reference.Validity.PartProjection
import Reference.Validity.PartAccess

/-! The element and range read judgments agree with the first step
of rebuilding a whole. A final covering range connects the callee's
postcondition to the next read of that same array. -/
namespace Reference.Validity.PartLoan
open PartWrite PartState PartContent PartReturn PartProjection BundleIndex
open BundleAlias (Length upper)

-- spec: core.check.element core.check.call.part
theorem select (ok : Evidence) {x : Parent} {t : Nat} {n : Option Length}
    (base : Target x t n) (p : Expr) (h : Nat) (i a b : Term) :
    (resolve ok ⟨x,p,.element i,h⟩ = .ok (.element t (project p (.element n i))) ↔
      ok h (.lt i (limit n p)) = true) ∧
    (resolve ok ⟨x,p,.part a b,h⟩ = .ok (.slice t (project p (.range n a b))) ↔
      ok h (.ordered a b (limit n p)) = true) := by
  cases base <;> simp [resolve,inspect,project,bind_ok,guard_success]

-- spec: core.check.element core.check.call.part
def allOf (n : Length) : Step := .range (some n) (.literal 0) (upper n)

-- spec: core.check.element core.check.call.part
def renewed (s : State) (t : Nat) (n : Length) : PartState.Output :=
  ⟨⟨.var s.fresh,s.fresh+1,s.facts⟩,⟨.array t n,.elements (.var s.fresh)⟩⟩

-- spec: core.check.element core.check.call.part
theorem loan (s : State) (t : Nat) (n : Length) :
    change s ⟨t,[allOf n]⟩ = .ok (renewed s t n) ∧
    project (renewed s t n).state.root (allOf n) = (renewed s t n).binding.post := by
  obtain ⟨w,b,r⟩ := terminal (.var s.fresh) s.root n t s.fresh
  exact ⟨(PartState.changed ..).mpr
    ⟨(written ..).mp w,rfl,rfl,(bound ..).mp b⟩,r⟩

-- spec: core.check.element core.check.call.part
theorem next (s : State) (t : Nat) (n : Length) (P : Expr → Prop)
    (promised : P (renewed s t n).binding.post) :
    P (project (renewed s t n).state.root (allOf n)) := by
  rwa [(loan s t n).2]

-- spec: core.check.element core.check.call.part
theorem from_slice (s : State) (t : Nat) (n : Length) (i : Term)
    (P : Expr → Prop) (promised : P (.index (renewed s t n).binding.post i)) :
    P (project (renewed s t n).state.root (.element (some n) i)) := promised

-- spec: core.check.element core.check.call.part
theorem to_slice (p : Expr) (n : Length) (i : Term) (P : Expr → Prop)
    (known : P (project p (.element (some n) i))) :
    P (.index (project p (allOf n)) i) := by
  rw [allOf,project,direct]
  exact known

-- spec: core.check.element core.check.call.part
theorem in_field (s : State) (l : FieldOpening.Level) (t : Nat) (n : Length)
    (free : ¬ FieldOpening.Mentions l) (j : Nat) (ne : l.index ≠ j) :
    let root := Expr.put s.root l.index (.var s.fresh)
    let o : PartState.Output :=
      ⟨⟨root,s.fresh+1,s.facts⟩,(renewed s t n).binding⟩
    change s ⟨t,[.field l,allOf n]⟩ = .ok o ∧
    project (field root l.index) (allOf n) = o.binding.post ∧
    field root j = field s.root j := by
  intro root o
  obtain ⟨w,b,r⟩ := terminal (.var s.fresh) (field s.root l.index) n t s.fresh
  refine ⟨(PartState.changed ..).mpr ⟨.through free ((written ..).mp w) .field,
    rfl,rfl,(bound ..).mp b⟩,?_,sibling _ _ _ _ ne⟩
  unfold root
  rw [PartContent.changed]
  exact r

end Reference.Validity.PartLoan
