import Reference.Validity.ArrivalLaw
import Reference.Validity.VersionRead
import Reference.Validity.Traversal

/-! The content of a listed place already in scope can be named at
both jumps. A binding introduced by the result expression has no such
incoming place. The test is its term at the branch point, before either
arm changes the store. -/
namespace Reference.Validity.JoinValue
open VersionPath VersionRead

-- spec: elab.join.value
structure Jump where
  content : Place → Option Statement
  written : List Place

-- spec: elab.join.value
structure Input where
  test : Tree Place
  before : Versions
  atJoin : Versions
  yes : Option Jump
  no : Option Jump

-- spec: elab.join.value
structure Equation where
  subject : Place × Nat
  condition : Statement
  positive : Statement
  negative : Statement
  deriving DecidableEq

variable (i : Input) (p : Place)

-- spec: elab.join.value
def Written (a b : Jump) := p ∈ a.written ∨ p ∈ b.written

-- spec: elab.join.value
def Given (e : Equation) :=
  ∃ a, i.yes = some a ∧ ∃ b, i.no = some b ∧ Written p a b ∧
    a.content p = some e.positive ∧ b.content p = some e.negative ∧
    e.subject = (p,i.atJoin p) ∧ e.condition = read i.before i.test

-- spec: elab.join.value
def equation : Option Equation := do
  let a ← i.yes
  let b ← i.no
  if p ∈ a.written ∨ p ∈ b.written then
    let x ← a.content p
    let y ← b.content p
    return ⟨(p,i.atJoin p),read i.before i.test,x,y⟩
  else none

-- spec: elab.join.value
theorem exact_equation (e : Equation) : equation i p = some e ↔ Given i p e := by
  rcases e with ⟨key,test,t,f⟩
  simp only [equation,Given,Written,Option.bind_eq_bind,Option.bind_eq_some_iff]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  refine exists_congr fun b => and_congr_right fun _ => ?_
  split
  · next w =>
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Equation.mk.injEq,w,true_and]
    constructor
    · rintro ⟨x,hx,y,hy,k,c,rfl,rfl⟩; exact ⟨hx,hy,k.symm,c.symm⟩
    · rintro ⟨hx,hy,k,c⟩; exact ⟨t,hx,f,hy,k.symm,c.symm,rfl,rfl⟩
  · next w => simp [w]

-- spec: elab.join.value
theorem absent : equation i p = none ↔ ¬ ∃ e, Given i p e := by
  simp only [← exact_equation]
  cases equation i p <;> simp

-- spec: elab.join.value
def Decision : Option Equation → Prop
  | some e => Given i p e
  | none => ¬ ∃ e, Given i p e

-- spec: elab.join.value
theorem decided (out : Option Equation) : equation i p = out ↔ Decision i p out := by
  cases out
  · exact absent ..
  · exact exact_equation ..

-- spec: elab.join.value
def stage : Stage Place (Option Equation) Unit :=
  Stage.ofDecision (fun key => Except.ok (ε := Unit) (equation i key))
    (Decision i) (fun key out => by rw [Except.ok.injEq,decided])

-- spec: elab.join.value logic.version
theorem frozen (e : Equation) (ok : equation i p = some e) (v : Versions) :
    e.condition = read v i.test ↔ ∀ a ∈ refs i.test, i.before a = v a := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := (exact_equation ..).mp ok
  rw [h,current]

-- spec: elab.join.value
theorem two_jumps (e : Equation) (ok : equation i p = some e) :
    ∃ a b, i.yes = some a ∧ i.no = some b ∧
      a.content p = some e.positive ∧ b.content p = some e.negative := by
  obtain ⟨a,x,b,y,_,l,r,_⟩ := (exact_equation ..).mp ok
  exact ⟨a,b,x,y,l,r⟩

end Reference.Validity.JoinValue
