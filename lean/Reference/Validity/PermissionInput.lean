import Reference.Validity.PermissionPlan

/-! Between argument analysis and permission search. For each explicit
parameter, the call supplies its written value and all occurrences read
back from passed entries. A default applies only when both sources are
absent. Retain every contribution for the agreement obligations. The
order records the sources and gives none priority in case of disagreement.
The following stage discharges those obligations and specializes the
entries, using the already determined ordinary arguments. -/
namespace Reference.Validity.PermissionInput
open PermissionPlan
variable {A E : Type}

-- spec: perm.find fn.contract.determined fn.contract.find
structure Slot (A : Type) where
  generic : Option A
  passed : List A
  fallback : Option A

-- spec: perm.find fn.contract.determined fn.contract.find
inductive Sources : Slot A → List A → Prop where
  | supplied : Sources ⟨some x,xs,d⟩ (x :: xs)
  | passed : Sources ⟨none,x :: xs,d⟩ (x :: xs)
  | defaulted : Sources ⟨none,[],some x⟩ [x]

-- spec: perm.find fn.contract.determined fn.contract.find
def collect (s : Slot A) : Except Unit (List A) :=
  match s.generic.toList ++ s.passed with
  | [] => match s.fallback with
    | none => .error ()
    | some x => .ok [x]
  | x :: xs => .ok (x :: xs)

-- spec: perm.find fn.contract.determined fn.contract.find
theorem collected (s : Slot A) (xs : List A) :
    collect s = .ok xs ↔ Sources s xs := by
  constructor
  · rcases s with ⟨_|x,(_|⟨y,ys⟩),_|d⟩ <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: perm.find fn.contract.determined fn.contract.find
theorem all_passed (h : Sources s xs) :
    (∀ a ∈ s.passed, a ∈ xs) ∧ (∀ a ∈ s.generic, a ∈ xs) ∧ xs ≠ [] := by
  cases h <;> simp
  all_goals intro _ m; exact .inr m

-- spec: perm.find fn.contract.determined fn.contract.find
theorem single_entry (x : A) (d : Option A) :
    collect ⟨none,[x],d⟩ = .ok [x] := rfl

-- spec: perm.find fn.contract.determined fn.contract.find
theorem written_and_passed (x y : A) (d : Option A) :
    collect ⟨some x,[y],d⟩ = .ok [x,y] := rfl

-- spec: perm.find fn.contract.determined fn.contract.find
theorem use_default (x : A) : collect ⟨none,[],some x⟩ = .ok [x] := rfl

-- spec: perm.find fn.contract.determined fn.contract.find
inductive AllSources : List (Slot A) → List (List A) → Prop where
  | nil : AllSources [] []
  | cons : Sources s x → AllSources ss xs → AllSources (s :: ss) (x :: xs)

-- spec: perm.find fn.contract.determined fn.contract.find
def stage : Stage (List (Slot A)) (List (List A)) Unit :=
  Stage.ofDecision (fun ss => ss.mapM collect) (AllSources) (by
    intro ss ys
    induction ss generalizing ys with
    | nil =>
      constructor
      · intro eq; cases eq; exact .nil
      · intro h; cases h; rfl
    | cons s ss ih =>
      rw [List.mapM_cons]
      cases h : collect s with
      | error e =>
        have no : ∀ x, ¬ Sources s x := fun x yes => by
          rw [← collected,h] at yes; cases yes
        exact iff_of_false (by intro bad; cases bad) (by
          intro bad; cases bad with | cons ok _ => exact no _ ok)
      | ok x =>
        cases t : ss.mapM collect with
        | error e =>
          exact iff_of_false (by intro bad; cases bad) (by
            intro bad; cases bad with
            | cons _ ok => rw [← ih,t] at ok; cases ok)
        | ok xs =>
          constructor
          · intro eq; cases eq; exact .cons ((collected ..).mp h) ((ih _).mp t)
          · intro ok
            cases ok with
            | cons a b =>
              rw [← collected,h] at a
              rw [← ih,t] at b
              cases a; cases b; rfl)

variable (specialize : Stage (List (List A)) (List Entry) E) (prior : List Use)

-- spec: perm.find fn.contract.determined fn.contract.find
def plan (c : Context) : Stage (List (Slot A)) (List Use) (Sum (Sum Unit E) Unit) :=
  (stage.thenDo specialize).thenDo (PermissionPlan.stage c prior)

-- spec: perm.find fn.contract.determined fn.contract.find
theorem planned (c : Context) (slots : List (Slot A)) (out : List Use) :
    (plan specialize prior c).check slots = .ok out ↔
      ∃ entries, (∃ args, AllSources slots args ∧ specialize.valid args entries) ∧
      Fills c (reserved entries ++ prior) entries out :=
  (plan specialize prior c).accepts ..

-- spec: perm.find fn.contract.determined fn.contract.find
theorem cannot_infer (c : Context) (slots : List (Slot A))
    (missing : ⟨none,[],none⟩ ∈ slots) :
    (plan specialize prior c).check slots = .error (.inl (.inl ())) := by
  apply ((plan specialize prior c).errors ..).mpr
  change ¬ ∃ xs, AllSources slots xs
  rintro ⟨xs,ok⟩
  induction ok with
  | nil => cases missing
  | cons h _ ih =>
    rcases List.mem_cons.mp missing with e|m
    · cases e; cases h
    · exact ih m

-- spec: perm.find fn.contract.determined fn.contract.find
theorem independent (slots : List (Slot A)) {a b : List Entry}
    (x : (stage.thenDo specialize).valid slots a)
    (y : (stage.thenDo specialize).valid slots b) : a = b :=
  (stage.thenDo specialize).unique x y

-- spec: perm.find fn.contract.determined fn.contract.find
theorem same_requests (c d : Context) (slots : List (Slot A))
    (x : (plan specialize prior c).check slots = .ok u)
    (y : (plan specialize prior d).check slots = .ok v) :
    ∃ entries, (stage.thenDo specialize).valid slots entries ∧
      Fills c (reserved entries ++ prior) entries u ∧
      Fills d (reserved entries ++ prior) entries v := by
  obtain ⟨a,ha,ua⟩ := (planned ..).mp x
  obtain ⟨b,hb,vb⟩ := (planned ..).mp y
  have eq := independent specialize slots (a := a) (b := b) ha hb
  subst b
  exact ⟨_,ha,ua,vb⟩

-- spec: perm.find fn.contract.determined fn.contract.find
theorem same_types (c d : Context) (slots : List (Slot A))
    (defs : c.definitions = d.definitions)
    (x : (plan specialize prior c).check slots = .ok u)
    (y : (plan specialize prior d).check slots = .ok v) :
    ∃ entries, Fills c (reserved entries ++ prior) entries u ∧
      Fills d (reserved entries ++ prior) entries v ∧
      ∀ q, Entry.omitted q ∈ entries →
        PermissionType.resolve c.definitions q.type = PermissionType.resolve d.definitions q.type := by
  obtain ⟨es,_,uc,vd⟩ := same_requests specialize prior c d slots x y
  exact ⟨es,uc,vd,fun _ _ => by rw [defs]⟩

end Reference.Validity.PermissionInput
