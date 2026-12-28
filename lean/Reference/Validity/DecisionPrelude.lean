import Reference.Validity.DecisionFunction

/-! The pre-amendment comparison fragment of chapter 5. In the expanded
language each of these decisions still uses only primitive tests. -/
namespace Reference.Validity.DecisionPrelude
open DecisionForm DecisionScan DecisionInput DecisionAtom

-- spec: logic.decide
inductive Original : Form → Prop where
  | number : Original (.numeric i kind op tail)
  | identity : Original (.bits i .identity)
  | related : Original (.bits i .related)
  | neg : Original p → Original (.neg p)
  | binary : Original p → Original q → Original (.binary op i p q)

-- spec: logic.decide
def permits : Form → Bool
  | .numeric .. | .bits _ .identity | .bits _ .related => true
  | .neg p => permits p
  | .binary _ _ p q => permits p && permits q
  | _ => false

-- spec: logic.decide
theorem permitted (f : Form) : permits f = true ↔ Original f := by
  constructor
  · induction f with
    | numeric => exact fun _ => .number
    | bits _ op => cases op <;> intro h
                   · exact .identity
                   · contradiction
                   · exact .related
                   · contradiction
    | neg _ ih => exact fun h => .neg (ih h)
    | binary _ _ _ _ l r =>
      intro h
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
      exact .binary (l a) (r b)
    | _ => intro bad; contradiction
  · intro original
    induction original <;> simp_all [permits]

-- spec: logic.decide logic.decide.forms
theorem primitive (r : Resolve) (ctx : Scope) (f : Form) (old : Original f)
    (q : Request) (mem : q ∈ requests ctx f) :
    select (r q.site q.scope).context q.atom = some .primitive := by
  induction old generalizing ctx with
  | neg _ ih => exact ih ctx mem
  | binary _ _ l h =>
    rw [split,List.mem_append] at mem
    exact mem.elim (l ctx) (h _)
  | _ => simp only [requests,List.mem_singleton] at mem; subst q; rfl

-- spec: logic.decide logic.decide.forms
theorem unchanged (r : Resolve) (ctx : Scope) (f : Form) (old : Original f) :
    Checked r ctx f ↔ ∀ q ∈ requests ctx f, Ready r q := by
  rw [Checked,← DecisionForm.all]
  constructor
  · intro ok q mem
    obtain ⟨_,use⟩ := ok q mem
    exact use.1
  · intro ready q mem
    exact ⟨_,ready q mem,(selected ..).mp (primitive r ctx f old q mem)⟩

-- spec: logic.decide logic.decide.decider
theorem methods {I X : Type} (src : DecisionFunction.Family I X) (i : I)
    (old : Original (src.form i)) (out : Program × (X → Bool))
    (ok : DecisionFunction.generate src i = .ok out) :
    (∀ op ∈ out.1.decisions, op = .primitive) ∧ (∀ x, out.2 x = true ↔ src.claim i x) := by
  have valid := (DecisionFunction.generated ..).mp ok
  refine ⟨?_,valid.2.2⟩
  intro op mem
  have member := List.mem_map_of_mem (f := some) mem
  rw [← choices _ _ _ valid.2.1] at member
  obtain ⟨q,h,eq⟩ := List.mem_map.mp member
  exact Option.some.inj (eq.symm.trans (primitive _ _ _ old q h))

end Reference.Validity.DecisionPrelude
