import Reference.Validity.JoinFactWhile

/-! A Boolean guard as read by a proof goal *after* exact intersection.
Atoms are resolved tests with their operand paths. The judgement reads
Boolean negation, positive conjunctions and negative disjunctions. It does
not split into cases on an atom. -/
namespace Reference.Validity.LoopExitGuard
open JoinFactFresh

-- spec: logic.facts.loop-exit logic.hole.fact
inductive Guard where
  | atom (test : Fact)
  | neg (child : Guard)
  | both (left right : Guard)
  | either (left right : Guard)
  deriving DecidableEq

-- spec: logic.facts.exits logic.facts.loop-exit
def tree : Guard → Fact
  | .atom t => .app (.rigid 10) t
  | .neg p => JoinFactWhile.negated (tree p)
  | .both p q => .app (.app (.rigid 11) (tree p)) (tree q)
  | .either p q => .app (.app (.rigid 12) (tree p)) (tree q)

-- spec: logic.facts.exits logic.facts.loop-exit
theorem faithful {p q : Guard} (h : tree p = tree q) : p = q := by
  induction p generalizing q <;> cases q <;>
    simp [tree,JoinFactWhile.negated] at h ⊢
  · exact h
  · rename_i ih _
    exact ih h
  · rename_i ih j _ _
    exact ⟨ih h.1,j h.2⟩
  · rename_i ih j _ _
    exact ⟨ih h.1,j h.2⟩

-- spec: logic.facts.loop-exit logic.hole.fact
def value (ρ : Fact → Bool) : Guard → Bool
  | .atom t => ρ t
  | .neg p => !(value ρ p)
  | .both p q => value ρ p && value ρ q
  | .either p q => value ρ p || value ρ q

-- spec: logic.facts.loop-exit logic.hole.fact
abbrev Signed := Bool × Guard

-- spec: logic.facts.loop-exit logic.hole.fact
def Holds (ρ : Fact → Bool) (s : Signed) := value ρ s.2 = s.1

-- spec: logic.facts.loop-exit logic.hole.fact
inductive Reads : Bool → Guard → Signed → Prop where
  | direct : Reads b p (b,p)
  | neg : Reads (!b) p t → Reads b (.neg p) t
  | bothL : Reads true p t → Reads true (.both p q) t
  | bothR : Reads true q t → Reads true (.both p q) t
  | eitherL : Reads false p t → Reads false (.either p q) t
  | eitherR : Reads false q t → Reads false (.either p q) t

-- spec: logic.facts.loop-exit logic.hole.fact
theorem sound (ρ : Fact → Bool) (h : Reads b p t) (hp : value ρ p = b) :
    Holds ρ t := by
  induction h with
  | direct => exact hp
  | neg _ ih => apply ih; simp [value] at hp; simp [← hp]
  | bothL _ ih => exact ih (Bool.and_eq_true _ _ |>.mp hp).1
  | bothR _ ih => exact ih (Bool.and_eq_true _ _ |>.mp hp).2
  | eitherL _ ih => simp [value] at hp; exact ih hp.1
  | eitherR _ ih => simp [value] at hp; exact ih hp.2

-- spec: logic.facts.loop-exit logic.hole.fact
def project (b : Bool) (p : Guard) : List Signed :=
  (b,p) :: match p with
  | .atom _ => []
  | .neg a => project (!b) a
  | .both a c => if b then project true a ++ project true c else []
  | .either a c => if b then [] else project false a ++ project false c

-- spec: logic.facts.loop-exit logic.hole.fact
theorem projected (b : Bool) (p : Guard) (t : Signed) :
    t ∈ project b p ↔ Reads b p t := by
  constructor
  · induction p generalizing b with
    | atom => rw [project]; simp only [List.mem_singleton]; rintro rfl; exact .direct
    | neg a ih =>
      rw [project,List.mem_cons]
      rintro (rfl|m)
      · exact .direct
      · exact .neg (ih _ m)
    | both a c l r =>
      rw [project,List.mem_cons]
      rintro (rfl|m)
      · exact .direct
      · cases b
        · cases m
        · exact (List.mem_append.mp m).elim (fun z => .bothL (l _ z)) (fun z => .bothR (r _ z))
    | either a c l r =>
      rw [project,List.mem_cons]
      rintro (rfl|m)
      · exact .direct
      · cases b
        · exact (List.mem_append.mp m).elim (fun z => .eitherL (l _ z)) (fun z => .eitherR (r _ z))
        · cases m
  · intro h
    induction h with
    | direct => rw [project.eq_def]; exact .head _
    | neg _ ih => rw [project]; exact .tail _ ih
    | bothL _ ih | eitherL _ ih => rw [project]; exact .tail _ (List.mem_append_left _ ih)
    | bothR _ ih | eitherR _ ih => rw [project]; exact .tail _ (List.mem_append_right _ ih)

end Reference.Validity.LoopExitGuard
