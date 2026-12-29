import Reference.Validity.LinearHome
import Reference.Validity.ReplaceFlow

/-! Project the homes at an exchange after reading its operand.
The destination of := is empty. The frame contains every unaffected
home, including other fields of the root and claims to storage itself.
Holdings are supplied by the whole values, never minted from snapshots. -/
namespace Reference.Validity.ReplaceHome
open LinearHome

-- spec: core.ctx.own core.ghost.homes core.check.replace
structure Value (A : Type) where
  content : A
  holdings : List Token

-- spec: core.ctx.own core.ghost.homes core.check.replace
structure World (A : Type) where
  place : Value A
  input : Option (Value A)
  result : Option (Value A)
  frame : List Token

variable {A : Type}

-- spec: core.ctx.own core.ghost.homes core.check.replace
def all (s : World A) :=
  (s.place.holdings ++ s.input.toList.flatMap Value.holdings) ++
    (s.result.toList.flatMap Value.holdings ++ s.frame)

-- spec: core.ctx.own core.ghost.homes core.check.replace
inductive Transfer : World A → World A → Prop where
  | replace : Transfer ⟨old,some v,none,z⟩ ⟨v,none,some old,z⟩

-- spec: core.ctx.own core.ghost.homes core.check.replace
def transfer : World A → Except Unit (World A)
  | ⟨x,some v,none,z⟩ => .ok ⟨v,none,some x,z⟩
  | _ => .error ()

-- spec: core.ctx.own core.ghost.homes core.check.replace
theorem transferred (s t : World A) : transfer s = .ok t ↔ Transfer s t := by
  constructor
  · rcases s with ⟨x,_|v,_|y,f⟩ <;> intro h <;> cases h
    exact .replace
  · intro h; cases h; rfl

-- spec: core.ctx.own core.ghost.homes core.check.replace
def stage (A : Type) : Stage (World A) (World A) Unit :=
  Stage.ofDecision transfer Transfer (transferred (A := A))

-- spec: core.ctx.own core.ghost.homes core.check.replace
theorem preserved {s t : World A} (h : transfer s = .ok t) :
    (all s).Perm (all t) ∧ (all s).Nodup = (all t).Nodup ∧
    t.result = some s.place ∧ s.input = some t.place ∧ t.frame = s.frame := by
  have perm : (all s).Perm (all t) := by
    cases (transferred ..).mp h with
    | @replace x v z =>
      simp [all]
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := x.holdings) (l₂ := v.holdings)).append_right z
  refine ⟨perm,propext perm.nodup_iff,?_⟩
  cases (transferred ..).mp h
  exact ⟨rfl,rfl,rfl⟩

-- spec: core.ctx.own core.ghost.homes core.check.replace
theorem counted {s t : World A} (h : transfer s = .ok t) (x : Token) :
    (all s).count x = (all t).count x := (preserved h).1.count_eq x

-- spec: core.ctx.own core.ghost.homes core.check.replace
theorem equal_terms (x : A) (p q : Nat) (h : p ≠ q) :
    let old : Value A := ⟨x,[.permission p]⟩
    let newValue : Value A := ⟨x,[.permission q]⟩
    transfer ⟨old,some newValue,none,[]⟩ = .ok ⟨newValue,none,some old,[]⟩ ∧
    old.content = newValue.content ∧ old.holdings ≠ newValue.holdings := by
  exact ⟨rfl,rfl,fun eq => h (Token.permission.inj (List.cons.inj eq).1)⟩

-- spec: core.ctx.own core.check.replace core.check.call.part
theorem projected {Tm LT : Type} (ops : ReplaceFlow.Effects Tm LT)
    (r : ReplaceFlow.Readers Tm LT)
    {i : ReplaceFlow.Input Tm LT} {o : ReplaceFlow.Output Tm LT}
    (ok : ReplaceFlow.Valid ops r i o) (old incoming rest : List Token) :
    ∃ a b, (r.operand i.start).valid i.arg a ∧ (r.place a.after).valid i.dest b ∧
      b.content = .whole o.old ∧
      ops.writes a b o.after ∧
      transfer ⟨⟨o.old,old⟩,some ⟨a.value,incoming⟩,none,rest⟩ =
        .ok ⟨⟨a.value,incoming⟩,none,some ⟨o.old,old⟩,rest⟩ := by
  obtain ⟨a,b,src,dst,ready,w,_⟩ := ok
  exact ⟨a,b,src,dst,ready.1,w,rfl⟩

end Reference.Validity.ReplaceHome
