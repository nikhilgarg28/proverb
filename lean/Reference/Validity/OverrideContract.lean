import Reference.Validity.SignatureView

/-! Agreement at an already aligned member. The inputs have the same
binder identities after renaming. Self and associated members have
been substituted. The expected fields use the authorized restatement
at precisely the applications being restated (RFCs 0041 and 0046).
Mode, binder and bound trees are in declaration order. The argument
and result types, proofs, needs and gives are the positioned fields. -/
namespace Reference.Validity.OverrideContract
open SignatureCall SignatureEntry SignatureView EquationPattern

-- spec: gen.trait.contract gen.trait.default.override
inductive Kind where
  | runtime
  | logical
  deriving DecidableEq

-- spec: gen.trait.contract gen.trait.default.override
structure Header where
  kind : Kind
  modes : List Expr
  binders : List Expr
  bounds : List Expr
  deriving DecidableEq

-- spec: gen.trait.contract gen.trait.default.override
structure Contract where
  header : Header
  fields : List Entry

-- spec: gen.trait.contract gen.trait.default.override gen.trait.contract.restate
def agree (expected written : Contract) : Except Unit (List Binding) :=
  if expected.header = written.header then restate expected.fields written.fields else .error ()

-- spec: gen.trait.contract gen.trait.default.override gen.trait.contract.restate
theorem matched (d w : Contract) (out : List Binding) :
    agree d w = .ok out ↔ d.header = w.header ∧ view d.fields = out ∧ view w.fields = out := by
  unfold agree
  split <;> simp_all [SignatureView.accepted]

-- spec: gen.trait.contract gen.trait.default.override
theorem mismatch (d w : Contract) (e : Unit) :
    agree d w = .error e ↔ d.header ≠ w.header ∨ view d.fields ≠ view w.fields := by
  cases e
  unfold agree
  split <;> simp_all [SignatureView.rejected]

-- spec: gen.trait.contract gen.trait.default.override
def stage (d : Contract) : Stage Contract (List Binding) Unit :=
  ⟨fun w out => d.header = w.header ∧ view d.fields = out ∧ view w.fields = out,
    fun w _ => d.header ≠ w.header ∨ view d.fields ≠ view w.fields,
    agree d,matched d,mismatch d⟩

-- spec: gen.trait.contract gen.trait.default.override
theorem wrong_kind (d w : Contract) (diff : d.header.kind ≠ w.header.kind) :
    agree d w = .error () :=
  (mismatch ..).mpr (.inl fun h => diff (congrArg Header.kind h))

-- spec: gen.trait.contract gen.trait.default.override gen.trait.contract.restate
theorem clients (original : List Entry) (d w : Contract) (out : List Binding)
    (ok : agree d w = .ok out) :
    select original w.fields .concrete = out ∧
    select original w.fields .throughBound = view original ∧
    select original w.fields .concrete = view d.fields :=
  SignatureView.clients original d.fields w.fields out
    ((SignatureView.accepted ..).mpr ((matched ..).mp ok).2)

end Reference.Validity.OverrideContract
