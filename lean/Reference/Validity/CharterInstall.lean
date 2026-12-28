import Reference.Validity.CharterLaws

/-! Admission consumes one independently checked proof for each of the
five signatures. Extract an actual Charter dictionary. The next step
can use it directly, including for a carrier with no decidable equality. -/
namespace Reference.Validity.CharterInstall
open CharterLaws Proverb

variable {R : Type} (o : Ops R)

-- spec: perm.charter gen.trait.laws
abbrev Report := (l : Law) → Option (PLift (Proved o l))

-- spec: perm.charter
def operations (c : Charter R) : Ops R := ⟨c.join,c.valid,c.empty⟩

-- spec: perm.charter gen.trait.laws
abbrev encode (laws : ∀ l, Proved o l) : Charter R :=
  let h := (agreement o).mp laws
  ⟨o.join,o.valid,o.empty,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

-- spec: perm.charter gen.trait.laws
theorem stored (c : Charter R) : ∀ l, Proved (operations c) l :=
  (agreement _).mpr ⟨c.comm,c.assoc,c.unit,c.valid_part,c.valid_empty⟩

-- spec: perm.charter
theorem recover (c : Charter R) :
    encode (operations c) (stored c) = c := by
  cases c; rfl

-- spec: perm.charter gen.trait.laws
def Complete (r : Report o) := ∀ l, (r l).isSome = true

-- spec: perm.charter
def Valid (r : Report o) (c : Charter R) := Complete o r ∧ operations c = o

-- spec: perm.charter
def Ready (r : Report o) :=
  ((r .comm).isSome && (r .assoc).isSome && (r .unit).isSome &&
    (r .validPart).isSome && (r .validEmpty).isSome)

-- spec: perm.charter
theorem ready (r : Report o) : Ready o r = true ↔ Complete o r := by
  simp only [Ready,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ l
    cases l <;> assumption
  · exact fun h => ⟨⟨⟨⟨h _,h _⟩,h _⟩,h _⟩,h _⟩

-- spec: perm.charter
def install (r : Report o) : Except Unit (Charter R) :=
  if h : Ready o r then
    .ok (encode o fun l => ((r l).get ((ready o r).mp h l)).down)
  else .error ()

-- spec: perm.charter
theorem installed (r : Report o) (c : Charter R) :
    install o r = .ok c ↔ Valid o r c := by
  unfold install
  split
  · rename_i h
    constructor
    · intro eq; cases eq
      exact ⟨(ready ..).mp h,rfl⟩
    · rintro ⟨_,eq⟩
      subst o; cases c; rfl
  · rename_i h
    exact ⟨fun e => (nomatch e),fun v => (h ((ready ..).mpr v.1)).elim⟩

-- spec: perm.charter
def stage := Stage.ofDecision (install o) (Valid o) (installed o)

-- spec: perm.charter gen.trait.laws
theorem possible :
    (∃ r c, (stage o).check r = .ok c) ↔ LawUses.Charter o.join o.empty o.valid := by
  rw [← agreement]
  constructor
  · rintro ⟨r,c,h⟩
    have same : operations c = o := (show Valid o r c from (Stage.accepts ..).mp h).2
    exact same ▸ stored c
  · intro laws
    refine ⟨fun l => some ⟨laws l⟩,encode o laws,?_⟩
    rw [Stage.accepts]
    exact ⟨fun _ => rfl,rfl⟩

-- spec: perm.charter gen.trait.laws
theorem omission (r : Report o) (l : Law) (absent : r l = none) :
    (stage o).check r = .error () := by
  rw [Stage.errors]
  rintro ⟨_,all,_⟩
  have := all l
  rw [absent] at this
  cases this

-- spec: perm.charter perm.charter.empty perm.invariant
theorem history (r : Report o) (h : (stage o).check r = .ok c) :
    letI : Charter R := c
    operations c = o ∧ StakeStore.Safe (StakeStore.initial : StakeStore.State R) ∧
    ∀ cs rs, (StakeTrace.stage (StakeStore.initial : StakeStore.State R)).check cs = .ok rs →
      ∀ recd ∈ rs, StakeStore.Safe recd.store := by
  exact ⟨(show Valid o r c from (Stage.accepts ..).mp h).2,StakeDeclaration.history (StakeEmpty.forget c)
    (i := some ⟨c.valid_empty⟩) (c := c) rfl⟩

end Reference.Validity.CharterInstall
