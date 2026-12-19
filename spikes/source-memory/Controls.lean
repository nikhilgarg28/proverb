import Lost
namespace Safe
open Source
-- Passing only a result sampled at zero admits a real access fault.
def sampled (s : Wallet) (p : Ptr) (op : Op) (k : Word → Code) (Q : Post) :=
  ∃ v t, issue s p op 0 = some (v,t) ∧ Checks t (k v) Q
def onReply (v : Word) : Code :=
  if v = 0 then .done 0 else .call ⟨0,4⟩ (.aload .sc) .done
def sampleBug : Code := .call z (.aload .relaxed) onReply
theorem sampleOK : sampled halfA z (.aload .relaxed) onReply retained :=
  ⟨0,halfA,atIssue (y := .half .atomic) rfl,.done rfl⟩

def uniform : Mem := fun _ => .atomic
def rest : Wallet := fun i => if i = 0 then .half .atomic else .full .atomic
theorem boot : balance uniform (join halfA rest) := by
  intro i; by_cases e : i = 0 <;> simp [uniform,join,halfA,rest,atZero,e,combine]
theorem sampleFault : Steps ⟨uniform,sampleBug⟩ ⟨uniform,.fault⟩ := by
  have e : Safe.set uniform 0 .atomic = uniform := Replay.setSame rfl
  have t := Step.instr uniform z (.aload .relaxed) onReply 1
  have h : Step ⟨uniform,sampleBug⟩ ⟨uniform,onReply 1⟩ := by
    change Step _ ⟨Safe.set uniform 0 .atomic,onReply 1⟩ at t
    rw [e] at t; exact t
  exact .next h (.next (.instr uniform ⟨0,4⟩ (.aload .sc) .done 0) (.refl _))

theorem mustReject (Q) : ¬Checks halfA sampleBug Q :=
  fun h => (safety sampleFault h boot).1

-- The state of a plain cell can remain equal even in an actual conflict.
def stateOnly (v : Word) (op : Op) :=
  ∃ r, perform 0 (.plain v) op = some (r,.plain v)
theorem sameStateRace (v : Word) :
    stateOnly v (.store v) ∧ stateOnly v .load ∧ ¬together (.store v) .load :=
  ⟨⟨0,rfl⟩,⟨v,rfl⟩,fun h => Bool.false_ne_true h.1⟩

-- Untrusted tests also run under deliberately weakened gates in Check.lean.
example : checkCell (.half (.plain 3)) (.store 3) 0 = none := rfl
example : checkCell (.full .dead) (.aload .relaxed) 0 = none := rfl
example : checkCell (.half .atomic) (.cas .release .acquire 0 1) 0 = none := rfl
example : issue halfA ⟨0,4⟩ (.aload .sc) 0 = none := rfl
end Safe
