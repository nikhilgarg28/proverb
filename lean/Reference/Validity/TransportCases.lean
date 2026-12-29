import Reference.Validity.TransportOrder
import Reference.Validity.LogicalScalar
import Reference.Validity.EquivalenceCases

/-! Examples of the resolved transport obligations. Argument identifiers
represent different terms even when their current values coincide. -/
namespace Reference.Validity.TransportCases
open Reference.Validity.Equivalence LogicalComparison TransportStep TransportPlan

variable {I V : Type} (val : I → V)

-- spec: logic.transport logic.eq.replace
def proof (k : Nat) (a b : I) (eq : val a = val b) : Request val :=
  ⟨k,.identity a b,.proved (by
    intro x y h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact eq)⟩

variable [DecidableEq I]

-- spec: logic.transport logic.eq.replace
theorem turn (a b : I) (eq : val a = val b) :
    requireType val [proof val 0 a b eq] [a] [b] = .ok [b] := by
  simp [requireType,run,applyAt,proof,asEquation,Body.diagnostic,change]

-- spec: logic.transport
theorem plain (a b : I) (ne : a ≠ b) :
    requireType val [] [a] [b] = .error () := by
  simp [requireType,run,ne]

-- spec: logic.transport
theorem nested (q : Request val) :
    applyAt val q [] = .error () := by
  unfold applyAt
  split
  · cases q.pos <;> rfl
  · rfl

-- spec: logic.transport
theorem alternatives (a b : I) (eq : val a = val b) (ne : a ≠ b) :
    applyAt val (proof val 0 a b eq) [a,a] = .ok [b,a] ∧
    applyAt val (proof val 1 a b eq) [a,a] = .ok [a,b] ∧
    [b,a] ≠ [a,b] := by
  simp [applyAt,proof,asEquation,Body.diagnostic,change,Except.map,ne]

-- spec: logic.transport
theorem two (a b c d : I) (h : val a = val b) (k : val c = val d) :
    let left := proof val 0 a b h
    let right := proof val 1 c d k
    run val [left,right] [a,c] = .ok [b,d] ∧
    run val [right,left] [a,c] = .ok [b,d] := by
  intro l r
  rw [TransportOrder.independent (List.Perm.swap r l []) (by simp [l,r,proof])]
  simp [l,r,applyAt,proof,asEquation,Body.diagnostic,change,Except.map,run]

-- spec: logic.transport mem.cell.identity
theorem no_address_cast {Cell Address : Type} (cell : V → Cell) (address : V → Address)
    (a b : I) (different : cell (val a) ≠ cell (val b)) (qs : List (Request val)) :
    address (val a) = address (val b) → requireType val qs [a] [b] = .error () := by
  intro _
  cases h : requireType val qs [a] [b] with
  | error => rfl
  | ok ys =>
    obtain ⟨path,rfl⟩ := (required ..).mp h
    have same := (equivalent val path).2
    exact (different (congrArg cell (List.cons.inj same).1)).elim

-- spec: logic.transport logic.eq.equiv
theorem token (env : I → Nat) (a b : I)
    (rel : holds (.related Eq (env a) (env b))) :
    let eq := (LogicalScalar.same .natural (env a) (env b)).2.2.1.mp rel
    move env [proof env 0 a b eq] (some (⟨"Token",[a],()⟩ : Item String I Unit)) =
      .ok (none,⟨"Token",[b],()⟩) := by
  simp [move,run,applyAt,proof,asEquation,Body.diagnostic,change]

-- spec: logic.transport logic.eq.replace
theorem inequality (env : I → Nat) (a b : I) (body) :
    applyAt env ⟨0,.before (fun i j => env i ≤ env j) a b,body⟩ [a] = .error () := rfl

-- spec: logic.transport logic.eq.equiv
theorem key_only (env : I → EquivalenceCases.Rec) (a b : I) (body) :
    applyAt env ⟨0,.related (fun i j => EquivalenceCases.keyRel (env i) (env j)) a b,body⟩
      [a] = .error () := rfl

-- spec: logic.transport
theorem index (i : Nat) (values : Nat → Nat) (same : values 0 = values (i+1)) :
    requireType values [] [0] [i+1] = .error () ∧
    requireType values [proof values 0 0 (i+1) same] [0] [i+1] = .ok [i+1] :=
  ⟨plain _ _ _ (Nat.zero_ne_add_one i),turn ..⟩

end Reference.Validity.TransportCases
