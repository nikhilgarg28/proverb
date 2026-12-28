import Reference.Validity.IndexRoute

/-! The declaration and every argument have already been resolved and
individually typed. A slot records the declared domain and the domain
of the actual argument. Preserve that type and the exact source atom.
The ordinary implementation selection has no input from this list. -/
namespace Reference.Validity.IndexRequest
open LogicalIndex IndexUse

variable {V X H W D E : Type}

-- spec: gen.trait.logical types.param.logical types.param.index
structure Slot (V X : Type) where
  domain : Domain
  actual : Nat
  arg : Written V X

-- spec: gen.trait.logical types.param.logical types.param.index
abbrev Term (V : Type) := Nat × Atom V

-- spec: gen.trait.logical types.param.logical types.param.index
def read (s : Slot V X) : Except Unit (Term V) :=
  declare .trait s.domain >>= fun t =>
    if t = s.actual then Prod.mk t <$> LogicalIndex.check s.arg else .error ()

-- spec: gen.trait.logical types.param.logical types.param.index
def Admitted (s : Slot V X) (arg : Term V) :=
  (∃ opaqueFlag, s.domain = .logical arg.1 opaqueFlag) ∧
  s.actual = arg.1 ∧ Forms s.arg arg.2

-- spec: gen.trait.logical types.param.logical types.param.index
theorem admitted (s : Slot V X) (arg : Term V) :
    read s = .ok arg ↔ Admitted s arg := by
  rcases arg with ⟨t,a⟩
  simp only [read,bind_ok,declaration,guard_success,map_ok,forms,Prod.mk.injEq,Admitted]
  constructor
  · rintro ⟨_,dom,eq,_,typed,rfl,rfl⟩; exact ⟨dom,eq.symm,typed⟩
  · rintro ⟨dom,eq,typed⟩; exact ⟨t,dom,eq.symm,a,typed,rfl,rfl⟩

-- spec: gen.trait.logical types.param.logical types.param.index
def arguments (xs : List (Slot V X)) := xs.mapM read

-- spec: gen.trait.logical types.param.logical types.param.index
theorem prepared (xs : List (Slot V X)) (ts : List (Term V)) :
    arguments xs = .ok ts ↔ Each Admitted xs ts :=
  traverse read Admitted xs (fun s _ => admitted s) ts

-- spec: gen.trait.logical types.param.logical types.param.index
def stage (V X : Type) : Stage (List (Slot V X)) (List (Term V)) Unit :=
  Stage.ofDecision arguments (Each Admitted) prepared

variable (select : Stage H (Supply W (Term V)) D)
  (prove : Stage (Term V × Term V) Unit E) (head : H)

-- spec: gen.trait.logical gen.impl.coherence
def after : Stage (List (Term V)) (Use W (Term V)) (Sum D Unit) where
  check ts := (IndexUse.stage select prove ts).check head
  valid ts := (IndexUse.stage select prove ts).valid head
  rejects ts := (IndexUse.stage select prove ts).rejects head
  accepts _ := Stage.accepts _ _
  errors _ := Stage.errors _ _

-- spec: gen.trait.logical gen.impl.coherence types.param.index
def application (X : Type) := (stage V X).thenDo (after select prove head)

-- spec: gen.trait.logical gen.impl.coherence types.param.index
theorem accepted (xs : List (Slot V X)) (u : Use W (Term V)) :
    (application select prove head X).check xs = .ok u ↔
      Each Admitted xs u.requested ∧ select.valid head u.source ∧
      IndexProof.Matches prove u.source.offered u.requested := by
  rw [Stage.accepts]
  change (∃ ts, Each Admitted xs ts ∧ (IndexUse.stage select prove ts).valid head u) ↔ _
  simp only [← Stage.accepts,IndexUse.accepted]
  constructor
  · rintro ⟨_,a,b,c,rfl⟩; exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨_,a,b,c,rfl⟩

-- spec: gen.trait.logical gen.impl.coherence types.param.index
theorem failed (xs : List (Slot V X)) :
    (application select prove head X).check xs = .error (.inr (.inr ())) ↔
      ∃ ts s, Each Admitted xs ts ∧ select.valid head s ∧ ¬ IndexProof.Matches prove s.offered ts := by
  rw [Stage.errors]
  change (∃ ts, Each Admitted xs ts ∧ (IndexUse.stage select prove ts).rejects head (.inr ())) ↔ _
  simp only [← Stage.errors,IndexUse.mismatch]
  exact ⟨fun ⟨t,a,s,b,c⟩ => ⟨t,s,a,b,c⟩,fun ⟨t,s,a,b,c⟩ => ⟨t,a,s,b,c⟩⟩

end Reference.Validity.IndexRequest
