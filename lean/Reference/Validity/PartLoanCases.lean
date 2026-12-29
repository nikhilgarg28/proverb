import Reference.Validity.PartLoan
import Reference.Validity.FieldCases
import Reference.Validity.BundleArray

/-! Observations of the call examples. For negative goals requiring a
list lemma we establish distinct content terms, not semantic inequality
of every interpretation of those terms. -/
namespace Reference.Validity.PartLoanCases
open PartWrite PartState PartContent PartLoan BundleIndex
open BundleAlias (Length)

-- spec: core.check.call.part
def point : FieldOpening.Level := ⟨[FieldCases.field 2,FieldCases.field 2],0⟩

-- spec: core.check.call.part
theorem bump (s : State) (p : Nat → Nat) (x : Nat)
    (post : p s.fresh = x + 1) (bound : x < 100) :
    let r := Expr.put s.root 0 (.var s.fresh)
    change s ⟨2,[.field point]⟩ =
      .ok ⟨⟨r,s.fresh+1,s.facts⟩,⟨.target 2,.var s.fresh⟩⟩ ∧
    field r 0 = .var s.fresh ∧ field r 1 = field s.root 1 ∧
    p s.fresh ≠ x ∧ p s.fresh ≤ 100 := by
  exact ⟨rfl,rfl,rfl,by omega,by omega⟩

-- spec: core.check.call.part
theorem saved :
    let f : Fact := ⟨0,[.field (.var 0) 0]⟩
    let s : State := ⟨.var 0,1,[f]⟩
    let o : Output := ⟨⟨.put s.root 0 (.var 1),2,[f]⟩,⟨.target 2,.var 1⟩⟩
    let read : Expr → Nat := fun x => match x with
      | .field (.var 0) 0 => 1
      | .var 1 => 2
      | _ => 0
    change s ⟨2,[.field point]⟩ = .ok o ∧
    f ∈ o.state.facts ∧ f.args.map read = [1] ∧
    read (field o.state.root 0) = 2 ∧ read (field o.state.root 0) ≠ 1 :=
  ⟨rfl,List.mem_singleton_self _,rfl,rfl,by decide⟩

-- spec: core.check.call.part values.open.dependent
theorem blocked (s : State) (rest : List Step) :
    change s ⟨2,.field (FieldFreeze.level FieldCases.buf 0) :: .field point :: rest⟩ =
      .error () := rfl

-- spec: core.check.element core.check.call.part
theorem sorted (s : State) (t i : Nat) (P : Expr → Prop) :
    ∀ n ∈ [Length.literal 3,.literal 0,.parameter i],
      change s ⟨t,[allOf n]⟩ = .ok (renewed s t n) ∧
      (P (renewed s t n).binding.post → P (project (renewed s t n).state.root (allOf n))) :=
  fun n _ => ⟨(loan ..).1,PartLoan.next s t n P⟩

-- spec: core.check.element core.check.call.part
theorem same_bound (s : State) (t : Nat) (i : Term) (known : i = .literal 3) :
    let n := Length.literal 3
    let p := (renewed s t n).state.root
    let step := Step.range (some n) (.literal 0) i
    change s ⟨t,[step]⟩ = .ok (renewed s t n) ∧
    project p step = project p (allOf n) ∧ project p step = .elements p := by
  subst i
  exact ⟨(loan ..).1,rfl,rfl⟩

-- spec: core.check.element core.check.call.part
theorem position (v : BundleArray.Snapshot A n) (writes : List (BundleArray.Snapshot A n))
    (i : Nat) :
    let xs := BundleArray.observe (BundleArray.update v writes)
    xs.length = n ∧ (i < xs.length → i < n) := by
  intro xs
  have eq : xs.length = n := BundleArray.length v writes
  exact ⟨eq,fun h => eq ▸ h⟩

-- spec: core.check.call.part
theorem unknown :
    let before : BundleArray.Snapshot Nat 3 := ⟨[7,1,2],rfl⟩
    let after : BundleArray.Snapshot Nat 3 := ⟨[0,1,2],rfl⟩
    let now := BundleArray.observe (BundleArray.update before [after])
    before.val[0]? = some 7 ∧ now.length = 3 ∧ now[0]? ≠ some 7 :=
  ⟨rfl,rfl,by decide⟩

-- spec: core.check.element core.check.call.part
theorem overwritten (v : Expr) (i : Term) :
    let p := Expr.set v i (.var 9)
    PartWrite.put (.var 9) v [.element (some (.literal 3)) i] = .ok p ∧
    project p (allOf (.literal 3)) ≠ .elements v := by
  refine ⟨rfl,?_⟩
  rw [allOf,project,direct]
  intro h
  have eq := Expr.elements.inj h
  have := congrArg sizeOf eq
  simp at this
  omega

-- spec: core.check.element core.check.call.part
theorem partial_again (s : State) (t : Nat) :
    let n := some (Length.literal 3)
    let step := Step.range n (.literal 0) (.literal 2)
    let p := Expr.splice s.root (.literal 0) (.literal 2) (.var s.fresh)
    let o : Output := ⟨⟨p,s.fresh+1,s.facts⟩,⟨.target t,.var s.fresh⟩⟩
    change s ⟨t,[step]⟩ = .ok o ∧ project p step ≠ o.binding.post :=
  ⟨rfl,fun h => by cases h⟩

-- spec: core.check.element core.check.call.part
theorem computed (s : State) (t k : Nat) :
    let n := Length.literal 3
    let step := Step.range (some n) (.literal 0) (.other k)
    let p := Expr.splice s.root (.literal 0) (.other k) (.var s.fresh)
    let o : Output := ⟨⟨p,s.fresh+1,s.facts⟩,⟨.target t,.var s.fresh⟩⟩
    change s ⟨t,[step]⟩ = .ok o ∧ project p (allOf n) ≠ o.binding.post :=
  ⟨rfl,fun h => by cases h⟩

-- spec: core.check.element core.check.call.part
theorem outer_index (s : State) (t k : Nat) :
    let n := Length.literal 3
    let step := Step.element (some (.literal 2)) (.other k)
    let p := Expr.set s.root (.other k) (.var s.fresh)
    let o : Output := ⟨⟨p,s.fresh+1,s.facts⟩,(renewed s t n).binding⟩
    change s ⟨t,[step,allOf n]⟩ = .ok o ∧
    project (project p step) (allOf n) ≠ o.binding.post :=
  ⟨rfl,fun h => by cases h⟩

-- spec: core.check.element core.check.call.part
theorem concrete (xs : List (List A)) (i : Nat) (ok : i < xs.length) (ys : List A) :
    (xs.set i ys)[i]? = some ys := by simp [ok]

-- spec: core.check.element core.check.alias
theorem returned (e : Env) (k b i j n : Nat) (low : e i = .literal 0)
    (high : e j = .literal n) (p : SepPath.Place)
    (before after : BundleArray.Snapshot A n) (src : List A) (given : after.val = src) :
    let held := BundleNamed.create e k b .exclusive (.range p (some (.literal n)) i j)
    PartCover.Whole (some (.literal n)) (e i) (e j) ∧
    (BundleNamed.holds held [.returning [k]]).outcome = .transfer ∧
    BundleArray.observe (BundleArray.update before [after]) = src := by
  obtain ⟨_,exit,eq⟩ := BundleArray.forwarded e k b low high p before after
  exact ⟨⟨_,rfl,low,high⟩,exit,eq.trans given⟩

end Reference.Validity.PartLoanCases
