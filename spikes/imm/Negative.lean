import Custody
import Program
import LLVM
open Demo Corp IMM Runtime
namespace Controls

-- The exact same choice of reads and coherence is accepted only after folding.
theorem invalidRewrite :
    Program.accepts (Program.workers true) (Program.traces true) Fold.G.rf Fold.G.co ∧
    ¬Program.accepts (Program.workers false) (Program.traces false) Fold.G.rf Fold.G.co :=
  ⟨Program.optimizedExecution,fun h =>
    Program.forbidGenerated h.2 (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)⟩

theorem parentCannotRead {c : Heap.Cell} : s3.heap 0 ≠ some (.job 0,c) :=
  noDoubleSpend (i := .job 1) (a := cell) rfl (by decide)

theorem cannotPackVacant : ¬Heap.finish s1.heap 0 region :=
  Heap.cannotPack (k := 0) (Heap.start initial.heap 0 region) rfl rfl

theorem afterInit : Heap.finish s2.heap 0 region := by
  intro k mem
  have eq : k = 0 := by simpa [region] using mem
  subst k; exact ⟨cell,put,rfl,rfl⟩

theorem cannotFreeFull : ¬Heap.Partial s2.heap 0 region (fun _ => none) := by
  intro h; exact Heap.cannotPack (k := 0) h rfl rfl afterInit

theorem cannotAccessFreed (v j) (c : Heap.Cell) :
    (finalState v).heap 0 ≠ some (.job j,c) :=
  noDoubleSpend (i := .retired) (a := taken) rfl (by simp)

theorem dispatchOnlyOnce (r : Slot) : s6.jobs 2 ≠ some (.queued,r) :=
  runningNoPoll (s := s6) (j := 2) (t := 3) ⟨executing,rfl⟩ r

theorem affinity : ¬fits child.kind 4 ∧ fits saved.kind 4 := ⟨by change (2:Nat) ≠ 4; decide,trivial⟩

theorem cannotJoinTwice (v : Nat) (g : Graph) {s}
    (after : Steps g (s13 v) s) (q) : s.jobs 1 ≠ some (.finished,q) :=
  joinedOnce after q

theorem cannotForgeClaim (v : Nat) : ¬ Receive (G v) 3 forkSend taskRecv := by
  intro h
  have bad : taskSend = forkSend := (realize v).ok.rfUnique (realize v).submit h.source
  cases bad

theorem noDup {s : Stake} {k} (h : s.qty k = 1) : ¬valid (merge s s) := by
  intro v; have := exclusive v h; omega

-- Mixed-mode SC ordering, distinct from arbitration. Opposite paths in
-- the union of PSC base and PSC fence edges invalidate a candidate.
theorem noSCCycle {g : Graph} (ok : g.Legal) {a b : Event} (e : g.pscBase a b)
    (f : g.pscF b a) : False :=
  ok.sc a (.more (.one (.inr e)) (.one (.inl f)))

theorem noIntervening {g : Graph} (ok : g.Legal) {r w z : Event}
    (rmw : g.rmw r w) (f : g.fre r z) (c : g.coe z w) : False :=
  ok.atomicity rmw ⟨z,f,c⟩

theorem finalCustody (v : UInt32) :
    Runtime.Steps (G v.toNat) initial (finalState v.toNat) ∧
    Runtime.Published (G v.toNat) (finalState v.toNat) :=
  ⟨run (realize v.toNat), (always (run (realize v.toNat))).2⟩

-- A word-sized pair cannot target two different objects.
example : LLVM.lowerPair (.read true .acquire 1 0) (.write true .release 2 1) none = none := by decide
end Controls
