import Reference.Validity.LawDictionary

/-! From all implementation proofs to one checked call. Both the checked
declarations and the instantiated application survive in the result. -/
namespace Reference.Validity.LawProgram
open LawApply LawDictionary WitnessRoute LawInvoke

variable {A T P E : Type}

-- spec: gen.trait.laws core.check.evidence
def Unique (ys : List (Entry A T P)) := ∀ a ∈ ys, ∀ b ∈ ys,
    a.dictionary = b.dictionary → a.member = b.member → a.signature = b.signature

-- spec: gen.trait.laws core.check.evidence
theorem selected (ys : List (Entry A T P)) (u : Unique ys)
    (d m : Nat) (s : Telescope A T P) :
    members ys d m = some ⟨.logical,.proof s⟩ ↔
    ∃ y ∈ ys, y.dictionary = d ∧ y.member = m ∧ y.signature = s := by
  let test := fun y : Entry A T P => decide (y.dictionary = d ∧ y.member = m)
  unfold members
  cases eq : ys.find? test with
  | none =>
    have no := List.find?_eq_none.mp eq
    constructor
    · intro h; contradiction
    · rintro ⟨y,mem,a,b,_⟩
      exact False.elim (no y mem (decide_eq_true ⟨a,b⟩))
  | some x =>
    have mem := List.mem_of_find?_eq_some eq
    have found := List.find?_some eq
    have matchKey : x.dictionary = d ∧ x.member = m := of_decide_eq_true found
    simp only [Option.map_some,Option.some.injEq,LawSurface.Method.mk.injEq,true_and,
      LawSurface.Result.proof.injEq]
    constructor
    · exact fun same => ⟨x,mem,matchKey.1,matchKey.2,same⟩
    · rintro ⟨y,h,a,b,rfl⟩
      exact u x mem y h (matchKey.1.trans a.symm) (matchKey.2.trans b.symm)

variable (p : Stage (A × T) Unit E) (field : Nat) (args : List A)
  (table : Table) (env : List Nat) (r : Route)

-- spec: gen.trait.laws
def useStage : Stage (List (Entry A T P)) (List (Entry A T P) × Output A P)
    (Sum Unit (LawApply.Error E)) where
  check ys := Prod.mk ys <$> (LawInvoke.stage p field args table env (members ys)).check r
  valid ys out := out.1 = ys ∧ (LawInvoke.stage p field args table env (members ys)).valid r out.2
  rejects ys := (LawInvoke.stage p field args table env (members ys)).rejects r
  accepts ys out := by
    cases out
    simp only [map_ok,Stage.accepts,Prod.mk.injEq]
    exact ⟨fun ⟨_,h,a,b⟩ => ⟨a.symm,b ▸ h⟩,fun ⟨a,h⟩ => ⟨_,h,a.symm,rfl⟩⟩
  errors ys e := by
    rw [← Stage.errors]
    cases (LawInvoke.stage p field args table env (members ys)).check r <;>
      simp [Functor.map,Except.map]

variable (holds : P → Prop)

-- spec: gen.trait.laws core.check.generic-logic
def stage := (LawDictionary.stage (accepts p) holds).thenDo (useStage p field args table env r)

-- spec: gen.trait.laws core.check.generic-logic
theorem checked (xs : List (Input (accepts p) holds)) (ys : List (Entry A T P)) (out : Output A P) :
    (stage p field args table env r holds).check xs = .ok (ys,out) ↔
    Each (Valid (accepts p) holds) xs ys ∧
      ∃ s, LawSurface.Chosen table env (members ys) field r s ∧ At p field args s out := by
  rw [Stage.accepts,← invoked,Stage.accepts]
  change (∃ zs, Each (Valid (accepts p) holds) xs zs ∧ ys = zs ∧
    (LawInvoke.stage p field args table env (members zs)).valid r out) ↔ _
  exact ⟨fun ⟨_,a,eq,b⟩ => eq.symm ▸ And.intro a b,fun ⟨a,b⟩ => ⟨ys,a,rfl,b⟩⟩

-- spec: gen.trait.laws core.check.generic-logic core.check.evidence
theorem sound (xs : List (Input (accepts p) holds)) (ys : List (Entry A T P)) (out : Output A P)
    (ok : (stage p field args table env r holds).check xs = .ok (ys,out)) :
    Resolves table env r out.dictionary ∧ out.member = field ∧ out.arguments = args ∧ holds out.fact := by
  obtain ⟨decls,invoke⟩ := (checked ..).mp ok
  exact justified p field args table env (members ys) holds
    (fun d => available _ _ xs ys decls d field) r out ((invoked ..).mpr invoke)

-- spec: gen.trait.laws core.check.generic-logic
theorem unused_law (xs : List (Input (accepts p) holds)) (x : Input (accepts p) holds)
    (mem : x ∈ xs) (no : ¬ LawMeaning.Proves (accepts p) holds x.signature) :
    (stage p field args table env r holds).check xs = .error (.inl ()) := by
  simp only [stage,Stage.thenDo,unused _ _ xs x mem no]

end Reference.Validity.LawProgram
