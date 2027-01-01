import Reference.StraightHeap
import Reference.StraightFields

/-! Reduce the safety proof to constructing one terminating execution.
The machine is deterministic, so the same execution accounts for every
reachable prefix, including states between a call and its return. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned

/-- The drop log only grows. Its final permutation therefore witnesses
both absence of duplicate drops on every prefix and coverage on return. -/
inductive Completes (P : Program) : Machine → Prop where
  | next {m n} : Step P m n → (dropped m).Sublist (dropped n) →
      Completes P n → Completes P m
  | done {m last v} : Returns P m last v → (dropped m).Sublist (dropped last) →
      v.ids = [] → (dropped last).Perm (List.range last.nextId) → Completes P m

variable {P : Program} {m n : Machine}

theorem Completes.after (run : Completes P m) (step : Step P m n) : Completes P n := by
  unfold Step at step
  cases run with
  | next h _ tail =>
    unfold Step at h
    rw [step] at h
    cases h
    exact tail
  | done h =>
    unfold Returns at h
    rw [step] at h
    cases h

theorem Completes.reachable (run : Completes P m) (path : Reaches P m n) :
    Completes P n := by
  induction path with
  | here => exact run
  | next _ step ih => exact ih.after step

theorem Completes.noFault (run : Completes P m) (reason : Fault) :
    ¬ Stuck P m reason := by
  rintro ⟨_,fault⟩
  cases run with
  | next h => unfold Step at h; rw [fault] at h; contradiction
  | done h => unfold Returns at h; rw [fault] at h; contradiction

theorem Completes.account (run : Completes P m) :
    ∃ n last v, Reaches P m n ∧ Returns P n last v ∧
      (dropped m).Sublist (dropped last) ∧ v.ids = [] ∧
      (dropped last).Perm (List.range last.nextId) := by
  induction run with
  | done h sub empty perm => exact ⟨_,_,_,.here,h,sub,empty,perm⟩
  | next step sub _ ih =>
    obtain ⟨n,last,v,path,h,tail,empty,perm⟩ := ih
    refine ⟨n,last,v,?_,h,sub.trans tail,empty,perm⟩
    clear h tail
    induction path with
    | here => exact .next .here step
    | next _ s ih => exact .next ih s

theorem safetyOfCompletion (complete : ∀ (env : Lean.Environment) rs entry rest,
    Accepted rs entry rest → BodyTypesInScope rs (entry::rest) →
    Completes (runtime env rs (entry::rest)) {pc := .exec entry.code}) :
    StraightLineSafety := by
  intro env rs entry rest accepted scopeOk P start m path
  have run := (complete env rs entry rest accepted scopeOk).reachable path
  obtain ⟨n,last,v,steps,h,sub,empty,perm⟩ := run.account
  refine ⟨?_,run.noFault _,run.noFault _,?_,n,last,v,steps,h,empty,perm⟩
  · cases run with
    | next step => exact .inl ⟨_,step⟩
    | done ret => exact .inr ⟨_,_,ret⟩
  · exact (perm.nodup_iff.mpr List.nodup_range).sublist sub

/-- The declaration step preserves all debts, in any frame. -/
theorem Completes.var {x : String} {t : Ty} {k : Body}
    (pc : m.pc = .exec (.var x t k))
    (rest : Completes P {m.alloc x t .empty with pc := .exec k}) :
    Completes P m := by
  cases m
  cases pc
  exact .next rfl (.refl _) rest

/-- Once a closed frame has released all locals, a unit return needs
only the accounting invariant, regardless of prior calls and drops. -/
theorem Completes.unit {heap types nextBlock nextId trace}
    (account : (dropped {heap,types,nextBlock,nextId,trace,pc := .deliver (anonymous [])}).Perm
      (List.range nextId)) :
    Completes P {heap,types,nextBlock,nextId,trace,pc := .exec (.ret (.const .unit) [])} := by
  let n : Machine := {heap,types,nextBlock,nextId,trace,pc := .deliver (anonymous [])}
  refine .next (n := n) rfl (.refl _) ?_
  exact .done (last := n) (v := anonymous []) rfl (.refl _) rfl account

end Reference.Straight
