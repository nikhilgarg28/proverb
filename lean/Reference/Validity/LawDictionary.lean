import Reference.Validity.LawInstall

/-! The input lists all law slots of resolved implementations, including
omissions. Resolution fixes each dictionary and member identity once.
Review every slot before exposing the dictionary, independently of calls.
The claim of the proof is indexed by this slot's dependent signature. -/
namespace Reference.Validity.LawDictionary
open LawApply LawMeaning LawInstall

variable {A T P : Type} (typed : A → T → Prop) (holds : P → Prop)

-- spec: gen.trait.laws core.check.generic-logic
structure Input where
  dictionary : Nat
  member : Nat
  signature : Telescope A T P
  source : Source (Proves typed holds signature)
  logical : source.expected.header.kind = .logical

-- spec: gen.trait.laws core.check.generic-logic
structure Entry (A T P : Type) where
  dictionary : Nat
  member : Nat
  signature : Telescope A T P
  body : OverrideMember.Result Unit

-- spec: gen.trait.laws core.check.generic-logic
def check (x : Input typed holds) :=
  Entry.mk x.dictionary x.member x.signature <$> install x.source

-- spec: gen.trait.laws core.check.generic-logic
def Valid (x : Input typed holds) (y : Entry A T P) :=
  y.dictionary = x.dictionary ∧ y.member = x.member ∧ y.signature = x.signature ∧
    Admits x.source y.body

-- spec: gen.trait.laws core.check.generic-logic
theorem checked (x : Input typed holds) (y : Entry A T P) :
    check typed holds x = .ok y ↔ Valid typed holds x y := by
  rw [check,map_ok]
  simp only [installed,Valid]
  constructor
  · rintro ⟨_,ok,rfl⟩; exact ⟨rfl,rfl,rfl,ok⟩
  · cases y
    rintro ⟨rfl,rfl,rfl,ok⟩; exact ⟨_,ok,rfl⟩

-- spec: gen.trait.laws core.check.generic-logic
def review (xs : List (Input typed holds)) := xs.mapM (check typed holds)

-- spec: gen.trait.laws core.check.generic-logic
theorem reviewed (xs : List (Input typed holds)) (ys : List (Entry A T P)) :
    review typed holds xs = .ok ys ↔ Each (Valid typed holds) xs ys :=
  traverse _ _ xs (fun x _ => checked typed holds x) ys

-- spec: gen.trait.laws core.check.generic-logic
def stage : Stage (List (Input typed holds)) (List (Entry A T P)) Unit :=
  Stage.ofDecision (review typed holds) (Each (Valid typed holds)) (reviewed typed holds)

-- spec: gen.trait.laws core.check.generic-logic
theorem unused (xs : List (Input typed holds)) (x : Input typed holds)
    (mem : x ∈ xs) (no : ¬ Proves typed holds x.signature) :
    (stage typed holds).check xs = .error () := by
  rw [Stage.errors]
  change ¬ ∃ ys, Each (Valid typed holds) xs ys
  rintro ⟨ys,all⟩
  induction all with
  | nil => contradiction
  | cons one _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact no (proved ((installed ..).mpr one.2.2.2))
    · exact ih tail

-- spec: gen.trait.laws
def members (ys : List (Entry A T P)) : LawSurface.Members A T P :=
  fun d m => (ys.find? fun y => decide (y.dictionary = d ∧ y.member = m)).map
    fun y => ⟨.logical,.proof y.signature⟩

-- spec: gen.trait.laws core.check.generic-logic
theorem established (xs : List (Input typed holds)) (ys : List (Entry A T P))
    (ok : Each (Valid typed holds) xs ys) :
    ∀ y ∈ ys, Proves typed holds y.signature := by
  induction ok with
  | nil => simp
  | cons one _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [one.2.2.1]; exact proved ((installed ..).mpr one.2.2.2)
    · exact ih _ tail

-- spec: gen.trait.laws
theorem available (xs : List (Input typed holds)) (ys : List (Entry A T P))
    (ok : Each (Valid typed holds) xs ys) (d m : Nat) (s : Telescope A T P)
    (found : members ys d m = some ⟨.logical,.proof s⟩) : Proves typed holds s := by
  obtain ⟨y,seen,same⟩ := Option.map_eq_some_iff.mp found
  simp only [LawSurface.Method.mk.injEq,LawSurface.Result.proof.injEq,true_and] at same
  rw [← same]
  exact established typed holds xs ys ok y (List.mem_of_find?_eq_some seen)

end Reference.Validity.LawDictionary
