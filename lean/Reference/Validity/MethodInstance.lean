import Reference.Validity.MethodSchedule
import Reference.Validity.DefaultAccess
import Reference.Validity.OverrideMember

/-! Inheritance reads a completed table. A missing check result is an
incomplete input to this step. It cannot serve as a source diagnostic.
The checked template has a distinguished slot for Self. Specialization
cannot capture any of its rigid locals, even inside nested applications. -/
namespace Reference.Validity.MethodInstance
open EquationPattern DefaultBody MethodDefault MethodSchedule SignatureSchedule

variable {A B E O F : Type}

-- spec: gen.trait.default
inductive Substitutes (selfType : Expr) : Pattern 1 → Expr → Prop where
  | self (i : Fin 1) : Substitutes selfType (.slot i) selfType
  | rigid (a : Atom) : Substitutes selfType (.leaf a) (.leaf a)
  | app : Substitutes selfType f g → Substitutes selfType x y →
      Substitutes selfType (.app f x) (.app g y)

-- spec: gen.trait.default
theorem replaces (x : Expr) (b : Pattern 1) (out : Expr) :
    instantiate x b = out ↔ Substitutes x b out := by
  constructor
  · rintro rfl
    induction b with
    | slot => exact .self _
    | leaf => exact .rigid _
    | app _ _ l r => exact .app l r
  · intro h
    induction h with
    | self | rigid => rfl
    | app _ _ l r => simp only [instantiate,fill] at l r ⊢; rw [l,r]

-- spec: gen.trait.default
structure Inherited (A : Type) where
  identity : LawTarget.Key
  kind : OverrideContract.Kind
  signature : Interface Expr
  body : Expr
  certificate : A

-- spec: gen.trait.default
def inheritAt (t : Table (Option A)) (k : Nat) (args : List Nat) (x : Expr)
    (m : Definition) : Except Unit (Inherited A) :=
  match t (key k m) with
  | some (some a) => .ok ⟨⟨k,args⟩,m.kind,expose x ⟨m.declared,none⟩,instantiate x m.scope.body,a⟩
  | _ => .error ()

-- spec: gen.trait.default
def Receives (t : Table (Option A)) (k : Nat) (args : List Nat) (x : Expr)
    (m : Definition) (out : Inherited A) :=
  out.identity = ⟨k,args⟩ ∧ out.kind = m.kind ∧ Visible x ⟨m.declared,none⟩ out.signature ∧
    Substitutes x m.scope.body out.body ∧ t (key k m) = some (some out.certificate)

-- spec: gen.trait.default
theorem inherited (t : Table (Option A)) (k : Nat) (args : List Nat) (x : Expr)
    (m : Definition) (out : Inherited A) :
    inheritAt t k args x m = .ok out ↔ Receives t k args x m out := by
  rcases out with ⟨id,kind,⟨name,contract,laws⟩,body,a⟩
  simp only [Receives,Visible,← replaces]
  constructor
  · unfold inheritAt
    split
    · rename_i b h
      intro eq
      cases eq
      exact ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,h⟩
    · intro eq; contradiction
  · rintro ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,h⟩
    rw [inheritAt,h]; rfl

-- spec: gen.trait.default
def stage (t : Table (Option A)) (k : Nat) (args : List Nat) (x : Expr) :
    Stage Definition (Inherited A) Unit :=
  Stage.ofDecision (inheritAt t k args x) (Receives t k args x) (inherited t k args x)

-- spec: gen.trait.default logic.unfold.defaults gen.trait.default.override
theorem reused (ds : List SignatureOrder.Link) (ordered : ∃ r, SignatureOrder.Order ds r)
    (p : Stage Obligation A E) (d : Library) (ids : List Nat) (final : Batch (Option A))
    (steps : Steps (Fires (fire ds (run p d))) (.ok (start d ids)) (.ok final))
    (done : final.todo = []) (k : Nat) (mem : k ∈ ids) (m : Definition) (atSite : d k = some m)
    (q : Stage (OverrideMember.Job B) O F) (contract : OverrideContract.Contract) :
    ∃ a, p.valid (abstractJob m) a ∧ ∀ args x, ∃ out,
      inheritAt final.saved k args x m = .ok out ∧ out.certificate = a ∧
      Substitutes x m.scope.body out.body ∧
      OverrideMember.check q contract (some ⟨k,args⟩) none = .ok (.inherited out.identity) ∧
      DefaultAccess.owner (.inherited out.identity.decl) = none := by
  obtain ⟨a,h,ok⟩ := saved ds ordered p d ids final steps done k mem m atSite
  refine ⟨a,ok,fun args x => ?_⟩
  have read : inheritAt final.saved k args x m =
      .ok ⟨⟨k,args⟩,m.kind,expose x ⟨m.declared,none⟩,instantiate x m.scope.body,a⟩ := by
    rw [inheritAt,h]
  exact ⟨_,read,rfl,(replaces ..).mp rfl,rfl,rfl⟩

end Reference.Validity.MethodInstance
