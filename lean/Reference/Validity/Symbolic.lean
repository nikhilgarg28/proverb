import Reference.Validity.Read

/-! Effects of symbolic writes on the local and logical contexts. These
claims reason about the contents of the updated store itself. -/
namespace Reference.Validity.Symbolic
open Proverb.CoreSpec

variable {Tm LT : Type} {S S' : State Tm LT} {x y : String} {l : Local Tm LT}
    {c : Content Tm LT} {K : Logic Tm LT} {D : Decls Tm LT}

-- spec: core.ctx core.check.move
theorem update (S : State Tm LT) (x y : String) (c : Content Tm LT) :
    (S.setContent x c).lookup y =
      (S.lookup y).map fun old => if y = x then {old with content := c} else old := by
  simp only [State.lookup, State.setContent]
  induction S.locals with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨k, v⟩ := a
    by_cases eq : k = x <;> by_cases same : k = y <;>
      simp_all [List.lookup, eq_comm] <;> grind

variable [DecidableEq Tm] {p : RPlace Tm}

-- spec: core.ctx.read core.check.call.part
theorem logic_here (w : WritesHere K D S p c S') : S'.logic = S.logic := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := w
  rfl

-- spec: core.ctx.read core.check.call.part core.check.case
theorem logic (w : Writes K D S p c S') : S'.logic = S.logic := by
  unfold Writes at w
  split at w
  · exact logic_here w
  · obtain ⟨_, arm, h⟩ := w
    exact (logic_here h).trans (logic_here arm)

-- spec: core.ctx.read core.check.call.part
theorem all_logic {ps} (w : WritesAll K D S ps S') : S'.logic = S.logic := by
  induction w with
  | nil => rfl
  | cons step _ ih => exact ih.trans (logic step)

-- spec: core.check.case core.check.move
theorem no_payload (S : State Tm LT) (r : Root) : S.payloadUnder ⟨r, []⟩ = none := by
  simp only [State.payloadUnder, List.find?_eq_none]
  intro entry _
  simp [RPlace.push, RPlace.prefixOf, List.isPrefixOf_length_pos_nil]

-- spec: core.check.move core.ctx
theorem root_effect (w : Writes K D S ⟨.loc x, []⟩ c S') (y : String) :
    S'.lookup y = (S.lookup y).map fun old => if y = x then {old with content := c} else old := by
  rw [Writes, no_payload] at w
  obtain ⟨z, a, b, eq, _, part, rfl⟩ := w
  change Root.loc x = .loc z at eq
  cases eq
  change Replace K D a.ty a.content [] c b at part
  have atRoot : ∀ {T v b}, Replace K D T v [] c b → b = c := by
    intro T v b h
    cases h
    rfl
  have same := atRoot part
  subst b
  exact update S x y c

-- spec: core.check.move core.ctx.read
theorem moved {T t} (ok : OperandOk K D S (.move (.loc x)) T t S') :
    ∃ a, S.lookup x = some ⟨T,a,.whole t⟩ ∧ S'.lookup x = some ⟨T,a,.moved⟩ ∧
      S'.logic = S.logic ∧ ∀ y, y ≠ x → S'.lookup y = S.lookup y := by
  cases ok with
  | move found _ _ _ _ w =>
    cases found with
    | loc h =>
      refine ⟨_, h, ?_, logic w, ?_⟩
      · rw [root_effect w, h]
        simp
      · intro y ne
        simp [root_effect w, ne]

-- spec: core.check.move core.check.copy
theorem cannot_reuse {T U t u S''} (ok : OperandOk K D S (.move (.loc x)) T t S') :
    ¬ OperandOk K D S' (.move (.loc x)) U u S'' ∧
    ¬ OperandOk K D S' (.copy (.loc x)) U u S'' := by
  obtain ⟨_, _, empty, _⟩ := moved ok
  constructor <;> intro use
  · cases use with
    | move h =>
      cases h with
      | loc other => cases empty.symm.trans other
  · cases use with
    | copy h =>
      cases h with
      | loc other => cases empty.symm.trans other

variable [DecidableEq LT] {O : Oracle Tm LT}

-- spec: core.check.move core.check.copy core.syntax.places
theorem reuse_labels (ctx : Read.Context D O) {g g' T t}
    (ok : Operands.one K D O S g (.move (.loc x)) = .ok ((T, t, S'), g')) :
    Operands.one K D O S' g' (.move (.loc x)) = .error "core.check.move" ∧
    Operands.one K D O S' g' (.copy (.loc x)) = .error "core.check.copy" := by
  have resolved := Places.localName K D O x
  obtain ⟨step, rfl⟩ := (Read.move_accepts K S g ctx resolved ..).mp ok
  obtain ⟨_, _, empty, _⟩ := moved step
  constructor
  · apply (Read.move_errors K S' _ ctx resolved _).mpr
    exact .inr ⟨_, _, _, .loc empty, rfl⟩
  · apply (Read.copy_errors K S' _ ctx resolved _).mpr
    exact .inr ⟨_, _, _, .loc empty, rfl⟩

end Reference.Validity.Symbolic
