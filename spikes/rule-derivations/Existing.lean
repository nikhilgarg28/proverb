import Contract
import Resolution

namespace Ground

/-- Package an existing total checker when the rule specifies the decision
but leaves diagnostic choice open. The caller must still prove exact success
against an independent relation. Every error must be a genuine rejection. -/
def Stage.ofDecision {I O E : Type} (run : I → Except E O) (allowed : I → O → Prop)
    (exactly : ∀ i o, run i = .ok o ↔ allowed i o) : Stage I O Unit where
  valid := allowed
  rejects i _ := ¬ ∃ o, allowed i o
  check i := (run i).mapError fun _ => ()
  accepts i o := by
    rw [← exactly]
    cases run i <;> simp [Except.mapError]
  errors i e := by
    cases e
    simp only [← exactly]
    cases run i <;> simp [Except.mapError]

open Reference.Organization

structure OrphanInput where
  home : String
  owner : String
  receiver : OrdinaryHead
  args : List OrdinaryHead

/-- The ordered head test in mod.coherence.orphan, after normalization.
    Anchored is the inductive rule in Resolution.lean. -/
def orphanStage : Stage OrphanInput Unit Unit :=
  Stage.ofDecision
    (fun q => orphanCheck q.home q.owner q.receiver q.args)
    (fun q _ => q.home = q.owner ∨ Anchored q.home (q.receiver :: q.args))
    (by intro q u; cases u; exact orphan ..)

end Ground
