import Reference.Validity.PartInstall

/-! The two specifications for an initialized plain field are kept
separate. A vacancy is a requirement on the input of :=, not permission
to insert an unstated Core instruction. The classification is made after
resolving the source place and checking that it can be written. -/
namespace Reference.Validity.ReplaceForm

-- spec: core.check.replace elab.table
inductive Policy where
  | pathRule
  | initializedRow

-- spec: core.check.replace core.check.element elab.table
inductive Path where
  | local
  | fields
  | element
  | underElement
  | payload

-- spec: core.check.replace core.check.assign
def simple : Path → Bool
  | .local | .fields => true
  | .element | .underElement | .payload => false

-- spec: core.check.replace core.check.assign elab.table
inductive Contents where
  | vacant
  | plain
  | occupied
  | partialRecord (remaining : List Nat)

-- spec: core.check.replace core.check.assign elab.table
inductive Form where
  | initializeSlot
  | requireVacancy
  | exchange
  | saveFields (live : List Nat)

-- spec: core.check.replace core.check.assign elab.table
inductive Step where
  | establishEmpty
  | save (id : Nat)
  | assign
  | replace
  | finish (id : Nat)
  | finishOld

-- spec: core.check.replace core.check.assign elab.table mach.assign
def steps : Form → List Step
  | .initializeSlot => [.assign]
  | .requireVacancy => [.establishEmpty,.assign]
  | .exchange => [.replace,.finishOld]
  | .saveFields live =>
    live.map Step.save ++ [.establishEmpty,.assign] ++ live.map Step.finish

-- spec: core.check.replace elab.table
def choose (policy : Policy) (path : Path) : Contents → Except Unit Form
  | .vacant => if simple path then .ok .initializeSlot else .error ()
  | .partialRecord live => if simple path then .ok (.saveFields live) else .error ()
  | .plain =>
    match policy with
    | .pathRule => if simple path then .ok .requireVacancy else .ok .exchange
    | .initializedRow => .ok .exchange
  | .occupied => .ok .exchange

-- spec: core.check.replace elab.table
inductive Select : Policy → Path → Contents → Form → Prop where
  | vacant : simple p = true → Select r p .vacant .initializeSlot
  | opened : simple p = true → Select r p (.partialRecord xs) (.saveFields xs)
  | bare : simple p = true → Select .pathRule p .plain .requireVacancy
  | other : simple p = false → Select .pathRule p .plain .exchange
  | table : Select .initializedRow p .plain .exchange
  | held : Select r p .occupied .exchange

-- spec: core.check.replace elab.table
theorem chosen (r : Policy) (p : Path) (c : Contents) (f : Form) :
    choose r p c = .ok f ↔ Select r p c f := by
  constructor
  · cases c with
    | vacant | partialRecord =>
      simp only [choose,guard_success,Except.ok.injEq]
      rintro ⟨h,rfl⟩; constructor; exact h
    | plain =>
      cases r with
      | pathRule =>
        cases e : simple p <;> simp [choose,e] <;> rintro rfl
        · exact .other e
        · exact .bare e
      | initializedRow => intro h; cases h; exact .table
    | occupied => intro h; cases h; exact .held
  · intro h
    cases h with
    | vacant ok | opened ok | other ok | bare ok => simp [choose,ok]
    | table | held => rfl

-- spec: core.check.replace elab.table
def stage (r : Policy) (p : Path) : Stage Contents Form Unit :=
  Stage.ofDecision (choose r p) (Select r p) (chosen r p)

-- spec: core.check.replace elab.table
theorem boundary (p : Path) (c : Contents) :
    choose .pathRule p c ≠ choose .initializedRow p c ↔
      (p = .local ∨ p = .fields) ∧ c = .plain := by
  cases c <;> cases p <;> simp [choose,simple]

-- spec: core.check.replace core.check.element elab.table
theorem mandatory (r : Policy) (p : Path)
    (special : p = .element ∨ p = .underElement ∨ p = .payload)
    (c : Contents) (f : Form) (ok : choose r p c = .ok f) :
    f = .exchange ∧ steps f = [.replace,.finishOld] := by
  have h : simple p = false := by rcases special with rfl|rfl|rfl <;> rfl
  cases (chosen ..).mp ok with
  | vacant e | opened e | bare e => simp [h] at e
  | other | table | held => exact ⟨rfl,rfl⟩

-- spec: core.check.replace elab.table mach.assign
theorem open_record (r : Policy) (p : Path) (h : simple p = true) (live : List Nat) :
    (choose r p (.partialRecord live)).map steps =
      .ok (live.map Step.save ++ [.establishEmpty,.assign] ++ live.map Step.finish) := by
  rw [(chosen ..).mpr (.opened h)]
  rfl

-- spec: core.check.replace elab.table
theorem incompatible :
    ¬ ∃ out, (choose .pathRule .fields .plain).map steps = .ok out ∧
      (choose .initializedRow .fields .plain).map steps = .ok out := by
  rintro ⟨out,a,b⟩
  have eq : Except.ok (ε := Unit) [Step.establishEmpty,.assign] =
      .ok [.replace,.finishOld] := a.trans b.symm
  cases eq

-- spec: core.check.replace elab.table mach.assign
theorem same_value (old newValue : A) :
    let p : PartInstall.Location (Option A) A :=
      ⟨id,fun _ v => some v,fun _ _ => rfl⟩
    PartInstall.exchange p (some old) newValue = .ok (some newValue,old) ∧
    p.install none newValue = some newValue :=
  ⟨rfl,rfl⟩

end Reference.Validity.ReplaceForm
