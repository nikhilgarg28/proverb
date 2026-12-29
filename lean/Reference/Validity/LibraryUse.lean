import Reference.Validity.LibraryBuild

/-! Link a particular comparison against the checked library. Each
dictionary belongs to the component at its position, after ordinary
resolution. The requested class must be present at every position. -/
namespace Reference.Validity.LibraryUse
open TupleCatalog LibraryBuild

-- spec: gen.std.tuple-impl
abbrev Class := Sum Runtime Relation

-- spec: gen.std.tuple-impl
def bound : Key → Class
  | .tuple _ r | .aggregate _ r => .inl r
  | .model _ r => .inr r

-- spec: gen.std.tuple-impl
structure Query where
  key : Key
  dict : Fin key.components → Option (Class × Nat)

-- spec: gen.std.tuple-impl
def Meets (q : Query) := ∀ i, ∃ id, q.dict i = some (bound q.key,id)

-- spec: gen.std.tuple-impl
def ready (q : Query) : Bool :=
  (List.finRange q.key.components).all fun i =>
    match q.dict i with
    | some (b,_) => decide (b = bound q.key)
    | none => false

-- spec: gen.std.tuple-impl
theorem enough (q : Query) : ready q = true ↔ Meets q := by
  simp only [ready,List.all_eq_true,List.mem_finRange,true_implies,Meets]
  apply forall_congr'
  intro i
  cases q.dict i with
  | none => simp
  | some pair => cases pair; simp

variable {C B E : Type}

-- spec: gen.std.tuple-impl
structure Instance (C : Type) where
  entry : Key × C
  request : Query

-- spec: gen.std.tuple-impl
def select (lib : Library C) (q : Query) : Except Unit (Instance C) :=
  if ready q then
    match lib.find? (fun d => decide (d.1 = q.key)) with
    | some d => .ok ⟨d,q⟩
    | none => .error ()
  else .error ()

-- spec: gen.std.tuple-impl
def Valid (lib : Library C) (q : Query) (out : Instance C) :=
  Meets q ∧ out.request = q ∧ out.entry.1 = q.key ∧
    ∃ pre post, lib = pre ++ out.entry :: post ∧ ∀ d ∈ pre, d.1 ≠ q.key

-- spec: gen.std.tuple-impl
theorem selected (lib : Library C) (q : Query) (out : Instance C) :
    select lib q = .ok out ↔ Valid lib q out := by
  have pick (d : Key × C) :
      lib.find? (fun a => decide (a.1 = q.key)) = some d ↔ d.1 = q.key ∧
        ∃ pre post, lib = pre ++ d :: post ∧ ∀ a ∈ pre, a.1 ≠ q.key := by
    simp [List.find?_eq_some_iff_append]
  cases out with | mk d r =>
    simp only [select,Valid,← enough,← pick]
    rw [guard_success]
    refine and_congr_right fun _ => ?_
    cases lib.find? (fun a => decide (a.1 = q.key)) <;> simp [eq_comm,and_comm]

-- spec: gen.std.tuple-impl
def stage (lib : Library C) : Stage Query (Instance C) Unit :=
  Stage.ofDecision (select lib) (Valid lib) (selected lib)

variable (ordinary : Stage (Key × B) C E) (src : Source B) (lib : Library C)
    (built : (LibraryBuild.stage ordinary).check src = .ok lib)

include built

-- spec: gen.std.tuple-impl
theorem admissible (q : Query) :
    (∃ out, select lib q = .ok out) ↔ Listed q.key ∧ Meets q := by
  rw [← (inventory built).2]
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨all,_,key,pre,post,eq,_⟩ := (selected ..).mp h
    refine ⟨⟨out.entry.2,?_⟩,all⟩
    rw [← key,eq]
    simp
  · rintro ⟨⟨c,mem⟩,all⟩
    rw [← enough] at all
    simp only [select,all,ite_true]
    cases h : lib.find? (fun a => decide (a.1 = q.key)) with
    | some d => exact ⟨_,rfl⟩
    | none => exact False.elim (List.find?_eq_none.mp h _ mem (decide_eq_true rfl))

-- spec: gen.std.tuple-impl gen.compile
theorem ordinary_origin (q : Query) (out : Instance C) (ok : select lib q = .ok out) :
    out.request = q ∧ out.entry.1 = q.key ∧ Meets q ∧
    ∃ body, src q.key = some body ∧ ordinary.valid (q.key,body) out.entry.2 := by
  obtain ⟨met,r,key,pre,post,eq,_⟩ := (selected ..).mp ok
  have mem : (q.key,out.entry.2) ∈ lib := by rw [← key,eq]; simp
  exact ⟨r,key,met,((every _ _ ((Stage.accepts ..).mp built) _ _).mp mem).2⟩

end Reference.Validity.LibraryUse
