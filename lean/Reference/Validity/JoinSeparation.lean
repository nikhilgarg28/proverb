import Reference.Validity.JoinTargetCases

/-! The listed-place presentation is meaningful on nonoverlapping
lists. Check this premise independently. For handwritten Core with
overlap, report the unresolved formation question without assigning
a source-language verdict. -/
namespace Reference.Validity.JoinSeparation
open VersionPath JoinRegion JoinTarget JoinView JoinFrame

-- spec: core.check.join core.check.loop
def Free (ws : List Place) := ws.Pairwise (fun a b => ¬ Overlap a b)

-- spec: core.check.join core.check.loop
def free : List Place → Bool
  | [] => true
  | p::ps => (ps.all fun q => !touches p q) && free ps

-- spec: core.check.join core.check.loop
theorem separate (ws : List Place) : free ws = true ↔ Free ws := by
  unfold Free
  induction ws with
  | nil => simp [free]
  | cons p ps ih =>
    simp only [free,List.pairwise_cons,List.all_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,ne_eq,overlap,ih]

-- spec: elab.join core.check.join core.check.loop
theorem from_source (order : List Place) (unique : order.Nodup) (ws : List Write) :
    free (listing order ws) = true := by
  rw [separate,Free]
  exact List.Pairwise.imp_of_mem
    (fun a b ne => JoinCoupling.separated a b ne) (JoinCoupling.one unique ws)

-- spec: core.check.join core.check.loop
theorem alone (h : Free ws) (m : p ∈ ws) (n : q ∈ ws) (above : Covers p q) : p = q := by
  induction ws with
  | nil => cases m
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp m with rfl|mp <;> rcases List.mem_cons.mp n with rfl|np
    · rfl
    · exact (head q np ((JoinRegion.split ..).mpr (.inl above))).elim
    · exact (head p mp ((JoinRegion.split ..).mpr (.inr above))).elim
    · exact ih tail mp np

-- spec: core.check.join core.check.loop
theorem fresh_at (old : Store) (freeOfOverlap : Free ws) (m : p ∈ ws) :
    observe old ws p = .projection p [] :=
  fresh m (fun _ n c => alone freeOfOverlap n m c) old

-- spec: core.check.join core.check.loop
theorem same_root (old other : Store) (a : Free xs) (b : Free ys)
    (m : p ∈ xs) (n : p ∈ ys) : observe old xs p = observe other ys p := by
  rw [fresh_at old a m,fresh_at other b n]

open JoinCases

-- spec: core.check.join core.check.loop
theorem overlap_question :
    free [root,x] = false ∧ free [x,x] = false ∧
    observe (point 0 1) [root,x] x = .projection root [0] ∧
    observe (point 0 1) [x,root] x = .projection x [] ∧
    observe (point 0 1) [root,x] x ≠ observe (point 0 1) [x,root] x :=
  ⟨rfl,rfl,rfl,rfl,by decide⟩

end Reference.Validity.JoinSeparation
