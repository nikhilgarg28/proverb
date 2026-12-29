import Reference.Validity.TailJoin

/-! A site is a resolved expression with its path to the enclosing
function body. A written return already identifies the function it
exits. Only a return annotation is tested here. A call's input # is
a different construct. -/
namespace Reference.Validity.TailBody
open TailEntry

-- spec: fn.contract.tail fn.contract.tail.branches
inductive Context where
  | blockLast | usingLast | ifArm | matchArm | group
  | statement | operand | condition | ifNoElse
  | loop | labeled | trying | closure
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
inductive Tail : Context → Prop where
  | block : Tail .blockLast
  | usingBody : Tail .usingLast
  | conditional : Tail .ifArm
  | arm : Tail .matchArm
  | group : Tail .group

-- spec: fn.contract.tail fn.contract.tail.branches
def forwards : Context → Bool
  | .blockLast | .usingLast | .ifArm | .matchArm | .group => true
  | _ => false

-- spec: fn.contract.tail fn.contract.tail.branches
theorem in_tail (x : Context) : forwards x = true ↔ Tail x := by
  constructor
  · cases x <;> intro h <;> first | constructor | cases h
  · intro h; cases h <;> rfl

-- spec: fn.contract.tail fn.contract.tail.branches
def chain (path : List Context) (xs : List Entry) : List Entry :=
  if path.all forwards then xs else []

-- spec: fn.contract.tail fn.contract.tail.branches
theorem forwarded (path : List Context) (xs ys : List Entry) :
    chain path xs = ys ↔
      ((∀ p ∈ path, Tail p) ∧ xs = ys) ∨ ((∃ p ∈ path, ¬Tail p) ∧ [] = ys) := by
  unfold chain
  cases h : path.all forwards with
  | true =>
    have ok := List.all_eq_true.mp h
    rw [ite_eq_left (rfl : true = true)]
    exact ⟨fun eq => .inl ⟨fun p m => (in_tail p).mp (ok p m),eq⟩,
      fun g => g.elim And.right fun ⟨⟨p,m,bad⟩,_⟩ =>
        (bad ((in_tail p).mp (ok p m))).elim⟩
  | false =>
    have miss : ∃ p ∈ path, ¬Tail p := by
      clear xs ys
      induction path with
      | nil => cases h
      | cons p ps ih =>
        cases e : forwards p with
        | false => exact ⟨_,List.mem_cons_self,fun t => by rw [(in_tail p).mpr t] at e; cases e⟩
        | true =>
          rw [List.all_cons,e,Bool.true_and] at h
          obtain ⟨q,m,bad⟩ := ih h
          exact ⟨q,.tail _ m,bad⟩
    rw [ite_eq_right (by decide : ¬false = true)]
    refine ⟨fun eq => .inr ⟨miss,eq⟩,?_⟩
    rintro (⟨all,_⟩|⟨_,eq⟩)
    · obtain ⟨p,m,bad⟩ := miss; exact (bad (all p m)).elim
    · exact eq

-- spec: fn.contract.tail.branches
structure Site where
  path : List Context
  writtenReturn : Bool
  value : Nat
  explicit : Option (List Nat)

-- spec: fn.contract.tail.branches
def Ends (s : Site) := s.writtenReturn = true ∨ ∀ p ∈ s.path, Tail p

-- spec: fn.contract.tail.branches
inductive Action where
  | checkReturn (value : Nat) (terms : Option (List Nat))
  | inner (value : Nat)
  deriving DecidableEq

-- spec: fn.contract.tail.branches
inductive Permitted (s : Site) : Action → Prop where
  | finish : Ends s → Permitted s (.checkReturn s.value s.explicit)
  | inner : ¬Ends s → s.explicit = none → Permitted s (.inner s.value)

-- spec: fn.contract.tail.branches
def decideSite (s : Site) : Except Unit Action :=
  if s.writtenReturn || s.path.all forwards then .ok (.checkReturn s.value s.explicit)
  else if s.explicit = none then .ok (.inner s.value) else .error ()

-- spec: fn.contract.tail.branches
theorem decided (s : Site) (a : Action) :
    decideSite s = .ok a ↔ Permitted s a := by
  have iff : (s.writtenReturn || s.path.all forwards) = true ↔ Ends s := by
    simp only [Ends,Bool.or_eq_true,List.all_eq_true,in_tail]
  constructor
  · unfold decideSite
    split
    · intro h; cases h; exact .finish (iff.mp ‹_›)
    · next neg =>
      split
      · intro h; cases h; exact .inner (fun g => neg (iff.mpr g)) ‹_›
      · intro h; cases h
  · intro h; cases h with
    | finish endAt => rw [decideSite,ite_eq_left (iff.mpr endAt)]
    | inner inner no =>
      rw [decideSite,ite_eq_right (fun m => inner (iff.mp m)),ite_eq_left no]

-- spec: fn.contract.tail.branches
def stage : Stage (List Site) (List Action) Unit :=
  Stage.ofDecision (fun xs => xs.mapM decideSite) (Each Permitted)
    (fun xs => traverse _ _ xs (fun s _ => decided s))

-- spec: fn.contract.tail.branches
theorem independent (a b : Site) (ha : Ends a) (hb : Ends b) :
    stage.check [a,b] = .ok [.checkReturn a.value a.explicit,.checkReturn b.value b.explicit] :=
  (stage.accepts ..).mpr (.cons (.finish ha) (.cons (.finish hb) .nil))

-- spec: fn.contract.tail.branches
theorem barrier (h : p ∈ s.path) (stop : ¬Tail p)
    (no : s.writtenReturn = false) (someTerms : s.explicit ≠ none) :
    decideSite s = .error () := by
  have off := Bool.eq_false_iff.mpr (fun m =>
    stop ((in_tail ..).mp ((List.all_eq_true.mp (show s.path.all forwards = true from m)) p h)))
  rw [decideSite,no,off,ite_eq_right (by decide),ite_eq_right someTerms]

end Reference.Validity.TailBody
