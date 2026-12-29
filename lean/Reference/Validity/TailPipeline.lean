import Reference.Validity.TailBind
import Reference.Validity.FieldCleanup

/-! Cross the boundary after checking the last expression, before
binding any entry of the outer let. The input state is taken just
before the tail call, with its vacancy order already resolved. -/
namespace Reference.Validity.TailPipeline
open TailEntry TailBlock TailBind TailCompare TailJoin ContractList

-- spec: fn.contract.tail fn.contract.tail.branches
structure Block where
  inner : Nat
  outer : Nat
  frame : Frame
  before : State
  entries : List Entry

-- spec: fn.contract.tail fn.contract.tail.branches
def across (b : Block) :=
  scan b.frame b.before (b.entries.map (transport b.inner b.outer))

-- spec: fn.contract.tail fn.contract.tail.branches
def Gives (b : Block) (es : List Entry) :=
  ∃ rows t, Crossing b.frame b.before (b.entries.map (transport b.inner b.outer)) rows t ∧
    exports rows = es

-- spec: fn.contract.tail fn.contract.tail.branches
def gives (b : Block) := exports (across b).1

-- spec: fn.contract.tail fn.contract.tail.branches
theorem given (b : Block) (es : List Entry) : gives b = es ↔ Gives b es := by
  constructor
  · intro h; exact ⟨_,_,(scanned ..).mp rfl,h⟩
  · rintro ⟨r,t,passed,rfl⟩
    rw [gives,across,(scanned ..).mpr passed]

-- spec: fn.contract.tail
def hand (labels : Names) (args : Args Nat) (b : Block) := deliver labels args (gives b)

-- spec: fn.contract.tail
def Hands (labels : Names) (args : Args Nat) (b : Block) (us : List Use) :=
  ∃ es, Gives b es ∧ Delivered labels args es us

-- spec: fn.contract.tail
theorem handed (labels : Names) (args : Args Nat) (b : Block) (us : List Use) :
    hand labels args b = .ok us ↔ Hands labels args b us := by
  simp only [hand,Hands,← given,delivered]
  exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩

-- spec: fn.contract.tail
def stage (labels : Names) (args : Args Nat) : Stage Block (List Use) Unit :=
  Stage.ofDecision (hand labels args) (Hands labels args) (handed labels args)

-- spec: fn.contract.tail fn.contract.tail.branches
def branch (edge : JoinFactMerge.Edge) (b : Block) : Arm := ⟨edge,b.outer,gives b⟩

-- spec: fn.contract.tail fn.contract.tail.branches
def finish (outer : Nat) (labels : Names) (args : Args Nat) (arms : List Arm) :
    Except Unit (Option (List Use)) :=
  match TailJoin.merge outer arms with
  | none => .ok none
  | some p => some <$> deliver labels args p.output

-- spec: fn.contract.tail fn.contract.tail.branches
def Finishes (outer : Nat) (labels : Names) (args : Args Nat) (arms : List Arm) :
    Option (List Use) → Prop
  | none => Valid outer arms none
  | some us => ∃ p, Valid outer arms (some p) ∧ Delivered labels args p.output us

-- spec: fn.contract.tail fn.contract.tail.branches
theorem finished (outer : Nat) (labels : Names) (args : Args Nat) (arms : List Arm)
    (out : Option (List Use)) :
    finish outer labels args arms = .ok out ↔ Finishes outer labels args arms out := by
  cases out <;> simp only [finish,Finishes,← merged,← delivered] <;>
    cases TailJoin.merge outer arms <;> simp [map_ok]

-- spec: fn.contract.tail fn.contract.tail.branches
def joinStage (outer : Nat) (labels : Names) (args : Args Nat) :
    Stage (List Arm) (Option (List Use)) Unit :=
  Stage.ofDecision (finish outer labels args) (Finishes outer labels args)
    (finished outer labels args)

-- spec: fn.contract.tail fn.contract.tail.branches
def residue (classify : Entry → ScopeEnd.Duty) (row : Row) : ScopeEnd.Tree Entry :=
  match row.2 with
  | .stay => .whole (classify row.1) row.1
  | .pass | .fill _ => .moved

-- spec: fn.contract.tail fn.contract.tail.branches values.open.owned
theorem cleanup (classify : Entry → ScopeEnd.Duty) (e : Entry) (d : Route) :
    (∃ sites, FieldCleanup.Plan (residue classify (e,d)) sites) ↔
      (d = .stay → classify e ≠ .linear) := by
  simp only [← FieldCleanup.planned]
  cases d <;> cases eq : classify e <;> simp [residue,FieldCleanup.plan,eq]

-- spec: fn.contract.tail fn.contract.tail.branches values.open.owned
theorem linear (h : classify e = ScopeEnd.Duty.linear) (sites : List (FieldCleanup.Site Entry)) :
    ¬FieldCleanup.Plan (residue classify (e,.stay)) sites := by
  intro ok
  exact (cleanup ..).mp ⟨sites,ok⟩ rfl h

end Reference.Validity.TailPipeline
