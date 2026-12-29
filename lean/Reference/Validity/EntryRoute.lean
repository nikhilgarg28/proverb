import Reference.Validity.EntryBody

/-! The entry designation is fixed before erasure. Only the selected executable, a harness test, or a defined extern can use an outside route. A call from checked code forwards all the original needs to ordinary discharge. -/
namespace Reference.Validity.EntryRoute
open RootKind EntryRequirements EntrySignature

-- spec: fn.entry.roots trust.abi.definition
inductive Target where
  | main (parameters : List Nat) (h : Header)
  | test (h : Header)
  | defined (callback : Bool) (d : Decl)
  | other (h : Header)

-- spec: fn.entry.roots trust.abi.definition
def header : Target → Header
  | .main _ h | .test h | .other h => h
  | .defined _ d => d.header

-- spec: fn.entry.roots trust.abi.definition
inductive Eligible : Target → List Kind → Prop where
  | main : EntryRequirements.Valid h ks → Eligible (.main [] h) ks
  | test : EntryRequirements.Valid h ks → Eligible (.test h) ks
  | defined : EntrySignature.Valid d o → Eligible (.defined cb d) o.required

-- spec: fn.entry.roots trust.abi.definition
def select : Target → Except Unit (List Kind)
  | .main [] h | .test h => EntryRequirements.stage.check h
  | .defined _ d => (EntrySignature.stage.check d).map Interface.required
  | _ => .error ()

-- spec: fn.entry.roots trust.abi.definition
theorem selected (t : Target) (ks : List Kind) : select t = .ok ks ↔ Eligible t ks := by
  constructor
  · cases t with
    | main args h =>
      cases args with
      | nil => exact fun a => .main ((Stage.accepts ..).mp a)
      | cons => intro a; cases a
    | test => exact fun a => .test ((Stage.accepts ..).mp a)
    | defined cb d =>
      rw [select]
      cases a : EntrySignature.stage.check d <;> intro eq <;> cases eq
      exact .defined ((Stage.accepts ..).mp a)
    | other => intro a; cases a
  · intro a
    cases a with
    | main g | test g => exact (EntryRequirements.stage.accepts ..).mpr g
    | defined g => rw [select,(EntrySignature.stage.accepts ..).mpr g]; rfl

-- spec: fn.entry.roots trust.abi.definition
def stage := Stage.ofDecision select Eligible selected

-- spec: fn.entry.roots trust.abi.definition
theorem requirements (a : Eligible t ks) : EntryRequirements.Valid (header t) ks := by
  cases a with
  | main g | test g => exact g
  | defined g => exact g.2.2.2.2

-- spec: fn.entry.roots trust.abi.definition
theorem same (d : Decl) :
    stage.check (.defined true d) = stage.check (.defined false d) := rfl

variable {O : Type} (ordinary : Stage (List Item) O Unit)

-- spec: fn.entry.roots trust.abi.definition
inductive Route (O : Type) where
  | supplied (frame : O)
  | boundary (kinds : List Kind)

-- spec: fn.entry.roots trust.abi.definition
inductive Caller where
  | checked | outside

-- spec: fn.entry.roots trust.abi.definition
inductive Dispatch (t : Target) : Caller → Route O → Prop where
  | call : ordinary.valid (header t).needs frame → Dispatch t .checked (.supplied frame)
  | grant : Eligible t ks → Dispatch t .outside (.boundary ks)

-- spec: fn.entry.roots trust.abi.definition
def dispatch (t : Target) : Caller → Except Unit (Route O)
  | .checked => (ordinary.check (header t).needs).map Route.supplied
  | .outside => (stage.check t).map Route.boundary

-- spec: fn.entry.roots trust.abi.definition
theorem dispatched (t : Target) (fromWho : Caller) (r : Route O) :
    dispatch ordinary t fromWho = .ok r ↔ Dispatch ordinary t fromWho r := by
  constructor
  · cases fromWho with
    | checked =>
      rw [dispatch]
      cases a : ordinary.check _ <;> intro eq <;> cases eq
      exact .call ((Stage.accepts ..).mp a)
    | outside =>
      rw [dispatch]
      cases a : stage.check _ <;> intro eq <;> cases eq
      exact .grant ((Stage.accepts ..).mp a)
  · intro a
    cases a with
    | call g => rw [dispatch,(ordinary.accepts ..).mpr g]; rfl
    | grant g => rw [dispatch,(stage.accepts ..).mpr g]; rfl

-- spec: fn.entry.roots trust.abi.definition
def route (t : Target) := Stage.ofDecision (dispatch ordinary t) (Dispatch ordinary t)
  (dispatched ordinary t)

-- spec: fn.entry.roots trust.abi.definition
theorem checked (t : Target) (r : Route O) :
    (route ordinary t).check .checked = .ok r ↔
      ∃ f, ordinary.valid (header t).needs f ∧ r = .supplied f := by
  rw [Stage.accepts]
  constructor
  · intro h; cases h; exact ⟨_,‹_›,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact .call h

-- spec: fn.entry.roots trust.abi.definition
theorem missing (t : Target) (bad : ordinary.rejects (header t).needs ()) :
    (route ordinary t).check .checked = .error () := by
  rw [Stage.errors]
  rintro ⟨_,a⟩
  cases a with
  | call h => exact ordinary.exclusive h bad

end Reference.Validity.EntryRoute
