import Reference.Validity.Stage

/-! Local parse choice at expression start, once the subgrammars have
delimited captures, angle names and the complete bar header. A bare
angle takes the qualified-path route. An incomplete header leaves
other parses available. Neither fallback constructs a closure. -/
namespace Reference.Validity.ClosurePrefix

-- spec: fn.closure.generics
inductive Start where
  | angle
  | brackets (captures : List Nat)
  | other

-- spec: fn.closure.generics
inductive Tail where
  | plain
  | names (binders : List Nat)
  | complete (binders params : List Nat)

-- spec: fn.closure.generics
structure Input where
  start : Start
  tail : Tail
  arrayAlternative : Bool

-- spec: fn.closure.generics
inductive Route where
  | qualified
  | closure (captures binders params : List Nat)
  | fallback

-- spec: fn.closure.generics
inductive Reads : Input → Route → Prop where
  | qualified : Reads ⟨.angle,t,b⟩ .qualified
  | generic : Reads ⟨.brackets cs,.complete ns ps,b⟩ (.closure cs ns ps)
  | ordinary : Reads ⟨.brackets cs,.plain,b⟩ .fallback
  | incomplete : Reads ⟨.brackets cs,.names ns,b⟩ .fallback
  | other : Reads ⟨.other,t,b⟩ .fallback

-- spec: fn.closure.generics
def read : Input → Route
  | ⟨.angle,_,_⟩ => .qualified
  | ⟨.brackets cs,.complete ns ps,_⟩ => .closure cs ns ps
  | _ => .fallback

-- spec: fn.closure.generics
theorem selected (x : Input) (r : Route) : read x = r ↔ Reads x r := by
  constructor
  · rintro rfl; rcases x with ⟨_|_|_,_|_|_,_⟩ <;> constructor
  · intro h; cases h <;> rfl

-- spec: fn.closure.generics
def stage : Stage Input Route Unit :=
  Stage.ofDecision (fun x => Except.ok (ε := Unit) (read x)) Reads
    (fun x r => by rw [Except.ok.injEq,selected])

-- spec: fn.closure.generics
theorem priority (cs ns ps : List Nat) :
    read ⟨.brackets cs,.complete ns ps,true⟩ = .closure cs ns ps ∧
    read ⟨.brackets cs,.complete ns ps,false⟩ = .closure cs ns ps := ⟨rfl,rfl⟩

-- spec: fn.closure.generics
theorem written (h : Reads x (.closure cs ns ps)) :
    x.start = .brackets cs ∧ x.tail = .complete ns ps := by cases h; exact ⟨rfl,rfl⟩

end Reference.Validity.ClosurePrefix
