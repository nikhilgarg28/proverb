import Reference.Validity.JoinFactFresh

/-! A path contributes a condition, pattern, current assignment, retained proof or declared postcondition. Facts local to inner statements end at the enclosing block. The resolved history records those origins separately from writes. -/
namespace Reference.Validity.JoinFactPath
open JoinFactFresh VersionPath

-- spec: logic.facts.exits
inductive Origin where
  | condition | pattern | currentValue | kept | promised | localStatement

-- spec: logic.facts.exits
inductive Action where
  | write (w : Place)
  | learn (origin : Origin) (fact : Fact)

-- spec: logic.facts.exits
inductive Establishes : Action → Fact → Prop where
  | condition : Establishes (.learn .condition p) p
  | pattern : Establishes (.learn .pattern p) p
  | current : Establishes (.learn .currentValue p) p
  | kept : Establishes (.learn .kept p) p
  | promised : Establishes (.learn .promised p) p

-- spec: logic.facts.exits
def supplies : Action → Fact → Bool
  | .write _,_ | .learn .localStatement _,_ => false
  | .learn _ q,p => decide (q = p)

-- spec: logic.facts.exits
theorem supplied (a : Action) (p : Fact) : supplies a p = true ↔ Establishes a p := by
  constructor
  · cases a with
    | write => intro h; cases h
    | learn o q =>
      cases o <;> simp only [supplies,decide_eq_true_eq] <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> simp [supplies]

-- spec: logic.facts.exits
def writes : Action → List Place
  | .write w => [w]
  | .learn .. => []

-- spec: logic.facts.exits
def footprint (xs : List Action) := xs.flatMap writes

/-- Histories run from newest to oldest. The prefix of an event is
exactly the collection of effects between learning a fact and this exit. -/
-- spec: logic.facts.exits
def Has (i : Top) (xs : List Action) (p : Fact) :=
  (Known i p ∧ Stable (footprint xs) p) ∨
  ∃ newer a older, xs = newer ++ a :: older ∧ Establishes a p ∧ Stable (footprint newer) p

-- spec: logic.facts.exits
def query (i : Top) (p : Fact) : List Action → Bool
  | [] => available i p
  | a::as => supplies a p || (untouched (writes a) p && query i p as)

-- spec: logic.facts.exits
theorem step (i : Top) (p : Fact) (a : Action) (xs : List Action) :
    Has i (a::xs) p ↔ Establishes a p ∨ (Stable (writes a) p ∧ Has i xs p) := by
  constructor
  · rintro (⟨top,stable⟩|⟨_|⟨b,bs⟩,e,later,eq,h,stable⟩)
    · obtain ⟨u,v⟩ := (parts _ _ _).mp (show Stable (writes a ++ footprint xs) p from
        by simpa [footprint] using stable)
      exact .inr ⟨u,.inl ⟨top,v⟩⟩
    · cases eq; exact .inl h
    · simp only [List.cons_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      obtain ⟨u,v⟩ := (parts _ _ _).mp (show Stable (writes a ++ footprint bs) p from
        by simpa [footprint] using stable)
      exact .inr ⟨u,.inr ⟨_,_,_,rfl,h,v⟩⟩
  · rintro (given|⟨safe,(⟨top,ok⟩|⟨bs,e,earlier,rfl,h,ok⟩)⟩)
    · exact .inr ⟨[],_,_,rfl,given,by simp [Stable,footprint]⟩
    · exact .inl ⟨top,by simpa [footprint] using (parts ..).mpr ⟨safe,ok⟩⟩
    · exact .inr ⟨a::bs,e,earlier,rfl,h,by simpa [footprint] using (parts ..).mpr ⟨safe,ok⟩⟩

-- spec: logic.facts.exits
theorem queried (i : Top) (p : Fact) (xs : List Action) : query i p xs = true ↔ Has i xs p := by
  induction xs with
  | nil => simp [query,Has,known,Stable,footprint]
  | cons x xs ih => rw [query,Bool.or_eq_true,Bool.and_eq_true,supplied,stable,ih,step]

-- spec: logic.facts.exits
theorem ends (i : Top) (p q : Fact) (xs : List Action) :
    query i p (.learn .localStatement q :: xs) = query i p xs := by
  simp [query,supplies,writes,untouched]

-- spec: logic.facts.exits logic.version
theorem lost (i : Top) (a : Place) (r : a ∈ VersionRead.refs p)
    (touch : Overlap w a) (xs : List Action) :
    ¬ Has i (.write w :: xs) p := by
  rw [step]
  rintro (h|⟨ok,_⟩)
  · cases h
  · exact ok a r w (.head _) touch

-- spec: logic.facts.exits
theorem again (i : Top) (w : Place) (xs : List Action) (p : Fact) :
    Has i (.learn .currentValue p :: .write w :: xs) p :=
  (step ..).mpr (.inl .current)

end Reference.Validity.JoinFactPath
