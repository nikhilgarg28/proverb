import Reference.Validity.TupleProgram
import Reference.Validity.TupleSyntaxCases

/-! A small proof provider for the chapter examples, parametric in
the already typed natural observations of u32 operands. Rigid tags
3, 4 and 5 are less-than, at-most and equality with a literal.
The provider proves exactly those facts whose comparison holds.
Each proof has the one proof identity 0 in this example. -/
namespace Reference.Validity.TupleArithmetic
open TupleOperand TupleValues SignatureRows
open VersionRead (Tree)

-- spec: types.tuple.dependent
inductive Holds : Tree (Option Nat) → Prop where
  | less : a < b → Holds (.app (.app (.rigid 3) (.ref (some a))) (.ref (some b)))
  | le : a ≤ b → Holds (.app (.app (.rigid 4) (.ref (some a))) (.ref (some b)))
  | equal : a = b → Holds (.app (.app (.rigid 5) (.ref (some a))) (.rigid b))

-- spec: types.tuple.dependent
def decideFact : Tree (Option Nat) → Except Unit Nat
  | .app (.app (.rigid 3) (.ref (some a))) (.ref (some b)) =>
      if a < b then .ok 0 else .error ()
  | .app (.app (.rigid 4) (.ref (some a))) (.ref (some b)) =>
      if a ≤ b then .ok 0 else .error ()
  | .app (.app (.rigid 5) (.ref (some a))) (.rigid b) =>
      if a = b then .ok 0 else .error ()
  | _ => .error ()

-- spec: types.tuple.dependent
theorem decided (t : Tree (Option Nat)) (v : Nat) :
    decideFact t = .ok v ↔ Holds t ∧ v = 0 := by
  constructor
  · unfold decideFact
    split
    · rw [guard_success]; rintro ⟨h,e⟩; cases e; exact ⟨.less h,rfl⟩
    · rw [guard_success]; rintro ⟨h,e⟩; cases e; exact ⟨.le h,rfl⟩
    · rw [guard_success]; rintro ⟨h,e⟩; cases e; exact ⟨.equal h,rfl⟩
    · intro h; cases h
  · rintro ⟨p,rfl⟩
    cases p <;> simp_all [decideFact]

-- spec: types.tuple.dependent
def data (x : Goal × Value) : Except Unit Unit :=
  match x.1.type.type,x.2 with
  | .rigid 0,.runtime _ _ => .ok ()
  | _,_ => .error ()

-- spec: types.tuple.dependent
theorem typed (x : Goal × Value) (u : Unit) :
    data x = .ok u ↔ x.1.type.type = .rigid 0 ∧ ∃ s m, x.2 = .runtime s m := by
  cases u
  rcases x with ⟨⟨pre,m,k,t⟩,v⟩
  rcases t with ⟨_|_⟩|_|⟨_,_⟩ <;> cases v <;> simp [data]

-- spec: types.tuple.dependent
def rules : Rules where
  term := Stage.ofDecision data (fun x _ => x.1.type.type = .rigid 0 ∧ ∃ s m, x.2 = .runtime s m) typed
  prove := Stage.ofDecision (fun g => decideFact g.type.type)
    (fun g v => Holds g.type.type ∧ v = 0) (fun g => decided g.type.type)

-- spec: types.tuple.dependent
theorem hole (g : Goal) (h : g.type.kind = .proof) :
    Accepts rules g .hole (.proof 0) ↔ Holds g.type.type := by
  constructor
  · intro a
    obtain ⟨_,_,b,_⟩ := (obligation ..).mp a
    exact b.1
  · intro a; exact .hole h ⟨a,rfl⟩

-- spec: types.tuple.dependent
theorem false_fact (g : Goal) (h : ¬Holds g.type.type) :
    (TupleOperand.stage rules g).check .hole = .error () :=
  unsolved rules g (by rintro ⟨_,a⟩; exact h a.1)

end Reference.Validity.TupleArithmetic
