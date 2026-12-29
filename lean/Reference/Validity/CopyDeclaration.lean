import Reference.Validity.NominalCopy

/-! Class restrictions on the data declarations as written in a Core program. -/
namespace Reference.Validity.CopyDeclaration
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.class.copy core.ctx.own.cell
def Compatible (copy plain linear : Bool) : Prop :=
  copy = true → plain = true ∧ linear = false

-- spec: types.class.copy core.ctx.own.cell
theorem flags (P : Program) (ok : P.checkDataDeclarations = .ok ()) :
    (∀ d ∈ P.structs, Compatible d.copy d.plain d.linear) ∧
    (∀ d ∈ P.enums, Compatible d.copy d.plain d.linear) := by
  unfold Program.checkDataDeclarations at ok
  split at ok
  · contradiction
  · simp only [bind_ok] at ok
    obtain ⟨_, _founded, _, _finite, _, _bound, data⟩ := ok
    obtain ⟨_, structs, _, _phantomStructs, _, _proofIndices, checks⟩ := data
    obtain ⟨_, _phantomEnums, _, enums, _⟩ := checks
    constructor
    · intro d mem
      have step := visits P.structs _ (fun x _ h => by split at h <;> cases h) structs d mem
      revert step
      dsimp only [Compatible]
      cases d.copy <;> cases d.plain <;> cases d.linear <;> intro h <;> first | decide | cases h
    · intro d mem
      have step := visits P.enums _ (fun x _ h => by
        split at h
        · cases h
        · split at h <;> cases h) enums d mem
      revert step
      dsimp only [Compatible]
      cases d.copy <;> cases d.plain <;> cases d.linear <;> intro h <;> first | decide | cases h

/-- A concrete drop function cannot be attached to a declaration whose
header promises that no cleanup is needed. Both declaration forms use
the same drop-signature validation in the actual checker. -/
-- spec: types.class.copy core.ctx.own.cell
theorem drops (P : Program) (ok : P.checkDataDeclarations = .ok ()) :
    (∀ d ∈ P.structs, d.plain = true → d.drop = none) ∧
    (∀ d ∈ P.enums, d.plain = true → d.drop = none) := by
  unfold Program.checkDataDeclarations at ok
  split at ok
  · contradiction
  · simp only [bind_ok] at ok
    obtain ⟨_, _founded, _, _finite, _, _bound, data⟩ := ok
    obtain ⟨_, _structs, _, _phantomStructs, _, _proofIndices, checks⟩ := data
    obtain ⟨_, _phantomEnums, _, _enums, _, checked, _⟩ := checks
    let ds := P.structs.map (fun d => (d.name, d.typeParams, d.drop, d.plain)) ++
      P.enums.map (fun d => (d.name, d.typeParams, d.drop, d.plain))
    have lawful : ∀ (x : String × List Kernel.TyParam × Option String × Bool) (_ : x ∈ ds),
        x.2.2.2 = true → x.2.2.1 = none := by
      intro x mem plain
      have step := visits ds _ (fun y _ h => by
        rcases y with ⟨name, params, drop, pl⟩
        cases drop with
        | none => cases h
        | some f =>
          cases pl <;> cases hs : P.fns.lookup f
          all_goals simp only [hs] at h
          all_goals repeat' split at h
          all_goals cases h) checked x mem
      rcases x with ⟨name, params, drop, pl⟩
      cases pl <;> cases drop <;> first | rfl | contradiction | cases step
    constructor
    · intro d m
      exact lawful _ (List.mem_append_left _ (List.mem_map.mpr ⟨d, m, rfl⟩))
    · intro d m
      exact lawful _ (List.mem_append_right _ (List.mem_map.mpr ⟨d, m, rfl⟩))

/-- Preparation changes the logical environment but keeps each original
struct, enum and union, including all of its class annotations. -/
-- spec: types.class.copy core.ctx.own.cell
theorem data_preserved {P Q : Program} (ready : P.prepareTypes = .ok Q) :
    Q.structs = P.structs ∧ Q.enums = P.enums := by
  unfold Program.prepareTypes at ready
  cases ds : P.snapshotDefinitions with
  | error e => simp [ds, Bind.bind, Except.bind] at ready
  | ok defs =>
    have eq : ({P with definitions := defs} : Program).withSnapshots = Q := by
      simpa [ds, Bind.bind, Except.bind, Pure.pure, Except.pure] using ready
    rw [← eq]
    unfold Program.withSnapshots
    split <;> exact ⟨rfl, rfl⟩

/-- The class annotations of each original declaration obey all three
restrictions together. The drop slot names a concrete cleanup function. -/
-- spec: types.class.copy core.ctx.own.cell
theorem program (P : Program) (ok : P.check = .ok ()) :
    (∀ d ∈ P.structs, d.copy = true → d.plain = true ∧ d.linear = false ∧ d.drop = none) ∧
    (∀ d ∈ P.enums, d.copy = true → d.plain = true ∧ d.linear = false ∧ d.drop = none) := by
  obtain ⟨_, headers, _, _⟩ := CopyParameters.checked_program P ok
  unfold Program.checkHeaders at headers
  simp only [bind_ok] at headers
  obtain ⟨_, _, Q, ready, _, data, _⟩ := headers
  obtain ⟨structs, enums⟩ := data_preserved ready
  obtain ⟨st, en⟩ := flags Q data
  obtain ⟨sd, ed⟩ := drops Q data
  rw [structs] at st sd
  rw [enums] at en ed
  constructor
  · intro d m h
    obtain ⟨plain, linear⟩ := st d m h
    exact ⟨plain, linear, sd d m plain⟩
  · intro d m h
    obtain ⟨plain, linear⟩ := en d m h
    exact ⟨plain, linear, ed d m plain⟩

-- spec: types.class.copy core.ctx.own.cell
theorem incompatible (P : Program)
    (bad : (∃ d ∈ P.structs, d.copy = true ∧ (d.linear = true ∨ d.drop.isSome = true)) ∨
      (∃ d ∈ P.enums, d.copy = true ∧ (d.linear = true ∨ d.drop.isSome = true))) : ∃ e, P.check = .error e := by
  cases verdict : P.check with
  | error e => exact ⟨e, rfl⟩
  | ok ok =>
    obtain ⟨st, en⟩ := program P verdict
    rcases bad with ⟨d, m, copy, conflict⟩ | ⟨d, m, copy, conflict⟩
    · obtain ⟨_, linear, drop⟩ := st d m copy
      simp [linear, drop] at conflict
    · obtain ⟨_, linear, drop⟩ := en d m copy
      simp [linear, drop] at conflict

-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem copy_record (P : Program) (ok : P.check = .ok ())
    (name : String) (args : List Ty) (indices : List KTm) (es : List Kernel.Ev)
    (d : StructDecl) (found : P.structs.find? (·.name == name) = some d)
    (copy : isCopy P (.named name args indices es) = true) :
    d.plain = true ∧ d.linear = false ∧ d.drop = none := by
  obtain ⟨_, _, selected, mark, _⟩ := (NominalCopy.declaration P name args indices es 63).mp copy
  have same := NominalCopy.unique (NominalCopy.Members.record d found) selected
  exact (program P ok).1 d (List.mem_of_find?_eq_some found) (same.1.trans mark)

-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem copy_variants (P : Program) (ok : P.check = .ok ())
    (name : String) (args : List Ty) (indices : List KTm) (es : List Kernel.Ev)
    (noStruct : P.structs.find? (·.name == name) = none)
    (d : EnumDecl) (found : P.enums.find? (·.name == name) = some d)
    (copy : isCopy P (.named name args indices es) = true) :
    d.plain = true ∧ d.linear = false ∧ d.drop = none := by
  obtain ⟨_, _, selected, mark, _⟩ := (NominalCopy.declaration P name args indices es 63).mp copy
  have same := NominalCopy.unique (NominalCopy.Members.variants d noStruct found) selected
  exact (program P ok).2 d (List.mem_of_find?_eq_some found) (same.1.trans mark)

end Reference.Validity.CopyDeclaration
