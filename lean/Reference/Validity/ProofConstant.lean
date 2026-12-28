import Reference.Validity.LiteralClass

/-! A proof position in a constant initializer. After elaborating the
proposition in the declaring environment, both a written proof and a
hole must return evidence of that very proposition. Evidence production
is an input. An unsuccessful proof attempt does not imply falsity. -/
namespace Reference.Validity.ProofConstant

-- spec: const.proof
inductive Form where
  | omitted | term | hole
  deriving DecidableEq

-- spec: const.proof
structure Input where
  path : List Nat
  goal : Prop
  form : Form
  evidence : Option (PLift goal)

-- spec: const.proof
structure Certificate where
  path : List Nat
  goal : Prop
  holds : goal

-- spec: const.proof
inductive Proves : Input → Certificate → Prop where
  | term (h : p) : Proves ⟨path,p,.term,some ⟨h⟩⟩ ⟨path,p,h⟩
  | hole (h : p) : Proves ⟨path,p,.hole,some ⟨h⟩⟩ ⟨path,p,h⟩

-- spec: const.proof
def check (i : Input) : Except Unit Certificate :=
  match i.form, i.evidence with
  | .omitted, _ | _, none => .error ()
  | _, some h => .ok ⟨i.path,i.goal,h.down⟩

-- spec: const.proof
theorem accepts (i : Input) (c : Certificate) :
    check i = .ok c ↔ Proves i c := by
  constructor
  · rcases i with ⟨path,p,f,e⟩
    cases f <;> cases e <;> simp [check] <;> rintro rfl <;> constructor
  · intro h; cases h <;> rfl

-- spec: const.proof
theorem errors (i : Input) :
    check i = .error () ↔ i.form = .omitted ∨ i.evidence = none := by
  rcases i with ⟨path,p,f,e⟩
  cases f <;> cases e <;> simp [check]

-- spec: const.proof
def stage : Stage Input Certificate Unit :=
  Stage.ofDecision check Proves accepts

-- spec: const.proof
theorem possible (path : List Nat) (p : Prop) (f : Form) :
    (∃ ev c, check ⟨path,p,f,ev⟩ = .ok c) ↔ f ≠ .omitted ∧ p := by
  constructor
  · rintro ⟨ev,c,h⟩
    have good := (accepts ..).mp h
    cases good <;> exact ⟨by decide, by assumption⟩
  · rintro ⟨present,h⟩
    refine ⟨some ⟨h⟩, ⟨path,p,h⟩, ?_⟩
    cases f <;> first | contradiction | rfl

-- spec: const.proof
theorem false_goal (i : Input) (bad : ¬ i.goal) : check i = .error () := by
  apply (errors i).mpr
  cases ev : i.evidence with
  | none => exact .inr rfl
  | some h => exact False.elim (bad h.down)

-- spec: const.proof
def declaration (slots : List Input) : Except Unit (List Certificate) := slots.mapM check

-- spec: const.proof
theorem checked (slots : List Input) (out : List Certificate) :
    declaration slots = .ok out ↔ Each Proves slots out :=
  traverse _ _ slots (fun i _ => accepts i) out

-- spec: const.proof
def declarationStage : Stage (List Input) (List Certificate) Unit :=
  Stage.ofDecision declaration (Each Proves) checked

-- spec: const.proof
theorem every_field (slots : List Input) (out : List Certificate)
    (ok : declaration slots = .ok out) :
    slots.map Input.path = out.map Certificate.path ∧ ∀ i ∈ slots, i.goal := by
  have all := (checked ..).mp ok
  clear ok
  induction all with
  | nil => simp
  | cons h _ ih =>
    cases h <;> exact ⟨congrArg (_ :: ·) ih.1, by
      intro i m
      rcases List.mem_cons.mp m with eq | later
      · subst i; assumption
      · exact ih.2 _ later⟩

open LiteralClass

/-- At the boundary with type formation, the slots are exactly the proof
positions of the chosen initializer, including the empty path for a
standalone proof. The other fields are checked by expression typing. -/
-- spec: types.class.literal const.proof
def establish (t : Ty) (paths : List (List Nat)) (slots : List Input) :
    Except Unit (List Certificate) :=
  if member [] t && decide (slots.map Input.path = paths) then declaration slots else .error ()

-- spec: types.class.literal const.proof
theorem initialized (t : Ty) (paths : List (List Nat)) (slots : List Input)
    (out : List Certificate) :
    establish t paths slots = .ok out ↔
      Has [] t ∧ slots.map Input.path = paths ∧ Each Proves slots out := by
  by_cases matchesPaths : slots.map Input.path = paths <;>
    cases h : member [] t <;> simp [establish, ← membership, h, matchesPaths, checked]

-- spec: const.proof
theorem positions (t : Ty) (paths : List (List Nat)) (slots : List Input)
    (out : List Certificate) (ok : establish t paths slots = .ok out) :
    out.map Certificate.path = paths ∧ ∀ i ∈ slots, i.goal := by
  obtain ⟨_,pathsEq,items⟩ := (initialized ..).mp ok
  obtain ⟨preserved,holds⟩ := every_field _ _ ((checked ..).mpr items)
  exact ⟨preserved.symm.trans pathsEq,holds⟩

-- spec: types.class.literal const.proof
def initializerStage (t : Ty) (paths : List (List Nat)) : Stage (List Input) (List Certificate) Unit :=
  Stage.ofDecision (establish t paths)
    (fun xs cs => Has [] t ∧ xs.map Input.path = paths ∧ Each Proves xs cs) (initialized t paths)

-- spec: types.class.literal const.proof
theorem header (size target : Nat) :
    (∃ ev out, establish (.base .proof) [[]] [⟨[],size = target,.hole,ev⟩] = .ok out) ↔
      size = target := by
  constructor
  · rintro ⟨ev,out,h⟩
    have valid := ((initialized ..).mp h).2.2
    cases valid with | cons p _ => cases p; assumption
  · intro h
    refine ⟨some ⟨h⟩,[⟨[],_,h⟩],?_⟩
    exact (initialized ..).mpr ⟨.base,rfl,.cons (.hole h) .nil⟩

-- spec: const.proof
theorem header_sizes (size : Nat) :
    ((∃ ev out, establish (.base .proof) [[]] [⟨[],size = 16,.hole,ev⟩] = .ok out) ↔ size = 16) ∧
    ((∃ ev out, establish (.base .proof) [[]] [⟨[],size = 8,.hole,ev⟩] = .ok out) ↔ size = 8) :=
  ⟨header .., header ..⟩

-- spec: types.class.literal const.proof
def refined (k : Kind) : Ty :=
  .derived ⟨k,[.resolved true,.resolved true],false,false⟩ [.base .integer,.base .proof]

-- spec: types.class.literal const.proof
theorem holds_proof (k : Kind) : Has [] (refined k) := by
  apply Has.derived _ rfl
  · intro t m
    simp at m
    rcases m with rfl | rfl <;> exact .base
  · exact (derives _ k).mp rfl |>.1

-- spec: types.class.literal const.proof types.param.const
theorem nonzero (k : Kind) :
    (∃ cs, establish (refined k) [[1]] [⟨[1], 1 ≠ 0,.hole,some ⟨by decide⟩⟩] = .ok cs) ∧
    establish (refined k) [[1]] [⟨[1], 0 ≠ 0,.hole,none⟩] = .error () ∧
    (∀ out, ConstParameter.admit .structureType
        (profile [] (.other 6) (refined k) true [[1]] []) ≠ .ok out) := by
  refine ⟨⟨[⟨[1],1 ≠ 0,by decide⟩],(initialized ..).mpr
    ⟨holds_proof k,rfl,.cons (.hole _) .nil⟩⟩,?_,?_⟩
  · simp [establish, membership, holds_proof, declaration, List.mapM_cons, check,
      Bind.bind, Except.bind]
  · intro out
    simp [parameter]

end Reference.Validity.ProofConstant
