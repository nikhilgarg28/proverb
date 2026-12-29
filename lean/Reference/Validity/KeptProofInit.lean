import Reference.Validity.KeptProofSupply

/-! A carried proof has a written template at its declaration. A local
proof used at a branch join can also get a template from a typed
initializer, as in the unannotated case of kept-proof-of-an-element.
The inference input here is a resolved current-value proposition. -/
namespace Reference.Validity.KeptProofInit
open KeptProofSupply VersionRead VersionPath JoinFactFresh

-- spec: logic.kept
structure Decl where
  mutable : Bool
  acrossIterations : Bool
  annotation : Option Fact
  first : Evidence

-- spec: logic.kept
def skeleton (g : Statement) : Fact := subst Prod.fst g

-- spec: logic.kept logic.version
theorem recover (v : Versions) (p : Fact) : skeleton (read v p) = p := by
  induction p <;> simp_all [skeleton,VersionRead.read,subst]

-- spec: logic.kept
def Shape (d : Decl) (p : Fact) : Prop :=
  d.mutable = true ∧
  (d.annotation = some p ∨
    (d.annotation = none ∧ d.acrossIterations = false ∧
      ∃ q, d.first.source = .term q ∧ skeleton q = p))

-- spec: logic.kept
def choose (d : Decl) : Except Unit Fact :=
  if d.mutable then
    match d.annotation with
    | some p => .ok p
    | none =>
      if d.acrossIterations then .error () else
      match d.first.source with
      | .term q => .ok (skeleton q)
      | .hole _ => .error ()
  else .error ()

-- spec: logic.kept
theorem chosen (d : Decl) (p : Fact) : choose d = .ok p ↔ Shape d p := by
  rw [choose,guard_success,Shape]
  apply and_congr_right
  intro _
  cases d.annotation <;> cases d.acrossIterations <;> cases d.first.source <;> simp

variable (v : Versions)

-- spec: logic.kept
def Admitted (d : Decl) (p : Fact) :=
  Shape d p ∧ KeptProofSupply.Valid p v d.first (read v p)

-- spec: logic.kept
def declare (d : Decl) : Except Unit Fact := do
  let p ← choose d
  let _ ← (KeptProofSupply.stage p v).check d.first
  return p

-- spec: logic.kept
theorem declared (d : Decl) (p : Fact) :
    declare v d = .ok p ↔ Admitted v d p := by
  simp only [declare,bind_ok,chosen,Stage.accepts,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨q,h,o,a,rfl⟩
    have eq : o = read v q := a.2.2
    rw [eq] at a
    exact ⟨h,a⟩
  · rintro ⟨h,a⟩
    exact ⟨p,h,_,a,rfl⟩

-- spec: logic.kept
def stage := Stage.ofDecision (declare v) (Admitted v) (declared v)

-- spec: logic.kept logic.kept.loop
theorem written (d : Decl) (p : Fact) (ok : declare v d = .ok p)
    (loop : d.acrossIterations = true) :
    d.mutable = true ∧ d.annotation = some p := by
  obtain ⟨⟨m,h⟩,_⟩ := (declared ..).mp ok
  exact ⟨m,h.resolve_right (by simp [loop])⟩

-- spec: logic.kept
theorem inferred (p : Fact) (j : Judge) (ok : j.valid (read v p) ()) :
    declare v ⟨true,false,none,j,.term (read v p)⟩ = .ok p :=
  (declared ..).mpr ⟨⟨rfl,.inr ⟨rfl,rfl,_,rfl,recover ..⟩⟩,ok,rfl,rfl⟩

end Reference.Validity.KeptProofInit
