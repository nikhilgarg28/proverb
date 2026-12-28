import Reference.Validity.Stage

/-! Signature construction over the finite graph of resolved logic
functions. Calls are syntactic edges, including unreachable branches.
Proof terms belong to a separate graph. A dependency is any finite path,
including paths through recursive definitions. -/
namespace Reference.Validity.DeciderReach

-- spec: logic.decide.computes logic.classical
inductive Ban where
  | classical | choose
  deriving DecidableEq

-- spec: logic.decide.computes
structure Body (n : Nat) where
  uses : List Ban
  calls : List (Fin n)

variable {n : Nat}
-- spec: logic.decide.computes
abbrev Graph (n : Nat) := Fin n → Body n

-- The default order package on Fin and two generic erase lemmas
-- depend on choice. Use decidable equality and structural proofs.
-- spec: logic.decide.computes
local instance : BEq (Fin n) := instBEqOfDecidableEq
-- spec: logic.decide.computes
local instance : LawfulBEq (Fin n) := instLawfulBEq

-- spec: logic.decide.computes
theorem retain {i x : Fin n} (diff : x ≠ i) {xs : List (Fin n)} (has : x ∈ xs) :
    x ∈ xs.erase i := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : y = i
    · subst y
      rw [List.erase_cons_head]
      exact (List.mem_cons.mp has).resolve_left diff
    · rw [List.erase_cons_tail (fun eq => e (eq_of_beq eq))]
      exact List.mem_cons.mpr ((List.mem_cons.mp has).imp_right ih)

-- spec: logic.decide.computes
theorem shorter {i : Fin n} {xs : List (Fin n)} (has : i ∈ xs) :
    (xs.erase i).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : y = i
    · subst y
      rw [List.erase_cons_head]
      exact Nat.lt_succ_self _
    · rw [List.erase_cons_tail (fun eq => e (eq_of_beq eq))]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp has).resolve_left (Ne.symm e)))

variable (g : Graph n) (bad : Ban)

-- spec: logic.decide.computes
inductive Path : Fin n → List (Fin n) → Prop
  | here : bad ∈ (g i).uses → Path i [i]
  | next : j ∈ (g i).calls → Path j rest → Path i (i :: rest)

-- spec: logic.decide.computes
def Reaches (i : Fin n) := ∃ path, Path g bad i path

-- spec: logic.decide.computes
inductive Within (allowed : List (Fin n)) : Fin n → Prop where
  | here : i ∈ allowed → bad ∈ (g i).uses → Within allowed i
  | next : i ∈ allowed → j ∈ (g i).calls → Within allowed j → Within allowed i

-- spec: logic.decide.computes
theorem unrestricted {i : Fin n} (h : Reaches g bad i) :
    Within g bad (List.finRange n) i := by
  obtain ⟨_,path⟩ := h
  induction path with
  | here use => exact .here (List.mem_finRange _) use
  | next call _ ih => exact .next (List.mem_finRange _) call ih

/-- If a path revisits the proposed start, take the suffix from its
last visit. Otherwise the entire path remains after removal. -/
-- spec: logic.decide.computes
theorem remove {allowed : List (Fin n)} (i : Fin n) {x : Fin n}
    (reach : Within g bad allowed x) :
    Within g bad (allowed.erase i) x ∨
      (bad ∈ (g i).uses ∨ ∃ j ∈ (g i).calls, Within g bad (allowed.erase i) j) := by
  induction reach with
  | @here x allowedX direct =>
    by_cases same : x = i
    · subst x; exact .inr (.inl direct)
    · exact .inl (.here (retain same allowedX) direct)
  | @next x j allowedX call _ ih =>
    cases ih with
    | inr found => exact .inr found
    | inl tail =>
      by_cases same : x = i
      · subst x; exact .inr (.inr ⟨j,call,tail⟩)
      · exact .inl (.next (retain same allowedX) call tail)

-- spec: logic.decide.computes
def search : Nat → List (Fin n) → Fin n → Option (List (Fin n))
  | 0, _, _ => none
  | fuel+1, allowed, i =>
    if i ∈ allowed then
      if bad ∈ (g i).uses then some [i]
      else ((g i).calls.findSome? (search fuel (allowed.erase i))).map (i :: ·)
    else none

-- spec: logic.decide.computes
theorem found (fuel : Nat) (allowed : List (Fin n)) (i : Fin n) (path : List (Fin n))
    (h : search g bad fuel allowed i = some path) : Path g bad i path := by
  induction fuel generalizing allowed i path with
  | zero => contradiction
  | succ fuel ih =>
    rw [search] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h
        exact .here (by assumption)
      · obtain ⟨rest,hit,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨pre,j,post,order,call,_⟩ := List.findSome?_eq_some_iff.mp hit
        exact .next (j := j) (by rw [order]; simp) (ih _ _ _ call)
    · contradiction

-- spec: logic.decide.computes
theorem missed {xs : List (Fin n)} {f : Fin n → Option (List (Fin n))}
    (h : xs.findSome? f = none) : ∀ j ∈ xs, f j = none := by
  simpa using h

-- spec: logic.decide.computes
theorem complete (fuel : Nat) (allowed : List (Fin n)) (i : Fin n)
    (enough : allowed.length ≤ fuel) (reach : Within g bad allowed i) :
    search g bad fuel allowed i ≠ none := by
  induction fuel generalizing allowed i with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst allowed
    cases reach <;> simp_all
  | succ fuel ih =>
    have present : i ∈ allowed := by cases reach <;> assumption
    have shorter : (allowed.erase i).length ≤ fuel := by
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (shorter present) enough)
    rw [search,ite_eq_left present]
    split
    · simp
    · rename_i notHere
      have next : ∃ j ∈ (g i).calls, Within g bad (allowed.erase i) j := by
        cases reach with
        | here _ direct => contradiction
        | @next _ j _ call tail =>
          exact (remove g bad i tail).elim (fun h => ⟨j,call,h⟩) (fun k => k.resolve_left notHere)
      obtain ⟨j,call,child⟩ := next
      intro noneFound
      exact ih _ _ shorter child (missed (Option.map_eq_none_iff.mp noneFound) j call)

-- spec: logic.decide.computes
def report (i : Fin n) := search g bad n (List.finRange n) i

-- spec: logic.decide.computes
theorem exact_report (i : Fin n) :
    report g bad i = none ↔ ¬ Reaches g bad i := by
  constructor
  · exact fun no yes => complete g bad n _ i (by simp) (unrestricted g bad yes) no
  · intro no
    cases h : report g bad i with
    | none => rfl
    | some path => exact (no ⟨path,found g bad _ _ _ _ h⟩).elim

end Reference.Validity.DeciderReach
