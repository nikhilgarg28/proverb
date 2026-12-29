import Reference.Validity.LawSurface
import Reference.Validity.Traversal

/-! After resolution, a law application retains the selected dictionary,
member, actual arguments and exact instantiated proof type. Nothing in
the output grants the ability to inspect the implementation's body. -/
namespace Reference.Validity.LawInvoke
open LawSurface LawApply WitnessRoute

-- spec: gen.trait.laws
structure Output (A P : Type) where
  dictionary : Nat
  member : Nat
  arguments : List A
  fact : P

variable {A T P E : Type} (p : Stage (A × T) Unit E) (field : Nat) (xs : List A)

-- spec: gen.trait.laws
def At (s : Selection A T P) (out : Output A P) :=
  out.dictionary = s.1 ∧ out.member = field ∧ out.arguments = xs ∧
  Applies (accepts p) s.2 xs out.fact

-- spec: gen.trait.laws
def applyAt : Stage (Selection A T P) (Output A P) (LawApply.Error E) where
  check s := Output.mk s.1 field xs <$> call p s.2 xs
  valid := At p field xs
  rejects s := Failure p s.2 xs
  accepts s out := by
    rw [map_ok]
    simp only [applied,At]
    constructor
    · rintro ⟨_,h,rfl⟩; exact ⟨rfl,rfl,rfl,h⟩
    · rcases out with ⟨d,f,a,t⟩
      rintro ⟨rfl,rfl,rfl,h⟩; exact ⟨_,h,rfl⟩
  errors s e := by
    rw [← failed]
    cases call p s.2 xs <;> simp [Functor.map,Except.map]

variable (table : Table) (env : List Nat) (methods : Members A T P)

-- spec: gen.trait.laws core.check.evidence
def stage := (LawSurface.stage table env methods field).thenDo (applyAt p field xs)

-- spec: gen.trait.laws core.check.evidence
theorem invoked (r : Route) (out : Output A P) :
    (stage p field xs table env methods).check r = .ok out ↔
      ∃ s, Chosen table env methods field r s ∧ At p field xs s out :=
  (stage p field xs table env methods).accepts ..

-- spec: gen.trait.laws core.check.evidence
theorem unavailable (r : Route) :
    (stage p field xs table env methods).check r = .error (.inl ()) ↔
      ¬ ∃ s, Chosen table env methods field r s :=
  (stage p field xs table env methods).errors ..

-- spec: gen.trait.laws
theorem rejected (r : Route) (e : LawApply.Error E) :
    (stage p field xs table env methods).check r = .error (.inr e) ↔
      ∃ s, Chosen table env methods field r s ∧ Failure p s.2 xs e :=
  (stage p field xs table env methods).errors ..

-- spec: gen.trait.laws core.check.evidence
theorem substitute (rs : List Route) (bs : List Nat) (ok : WitnessBinding.Instantiates table env rs bs)
    (r direct : Route) (via : WitnessBinding.substitute rs r = some direct) :
    (stage p field xs table bs methods).check r =
      (stage p field xs table env methods).check direct := by
  simp only [stage,Stage.thenDo,LawSurface.stage,Stage.ofDecision,
    specialized table env methods field rs bs ok r direct via]

-- spec: gen.trait.laws
theorem justified (holds : P → Prop)
    (laws : ∀ d s, methods d field = some ⟨.logical,.proof s⟩ →
      LawMeaning.Proves (accepts p) holds s)
    (r : Route) (out : Output A P) (ok : (stage p field xs table env methods).check r = .ok out) :
    Resolves table env r out.dictionary ∧ out.member = field ∧ out.arguments = xs ∧ holds out.fact := by
  obtain ⟨s,⟨path,entry⟩,eq,f,a,app⟩ := (invoked ..).mp ok
  exact ⟨eq.symm ▸ path,f,a,LawMeaning.instantiate _ _ (laws _ _ entry) app⟩

end Reference.Validity.LawInvoke
