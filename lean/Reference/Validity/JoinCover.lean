import Reference.Validity.JoinRegion

/-! A pointwise definition avoids imposing a sort order on the
language. The syntactic declaration order fixes emission. -/
namespace Reference.Validity.JoinCover
open VersionPath JoinRegion

-- spec: elab.join
def Root (ps : List Place) (q : Place) := q ∈ ps ∧ ∀ p ∈ ps, Covers p q → p = q

-- spec: elab.join
def selected (ps : List Place) (q : Place) :=
  ps.any (fun p => decide (p = q)) &&
    ps.all (fun p => !covers p q || decide (p = q))

-- spec: elab.join
theorem root (ps : List Place) (q : Place) : selected ps q = true ↔ Root ps q := by
  simp only [Root,selected,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    exists_eq_right,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,covered]
  refine and_congr Iff.rfl (forall_congr' fun p => forall_congr' fun m => ?_)
  constructor
  · intro h a; exact h.elim (fun n => (n a).elim) id
  · intro h
    cases t : covers p q with
    | true => exact .inr (h ((covered ..).mp t))
    | false => exact .inl fun c => by rw [(covered ..).mpr c] at t; cases t

-- spec: elab.join
theorem exists_above (m : q ∈ ps) : ∃ r, Root ps r ∧ Covers r q := by
  suffices bounded : ∀ n, ∀ q ∈ ps, q.path.length < n → ∃ r, Root ps r ∧ Covers r q from
    bounded _ q m (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ lt; exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro q member lt
    have either (xs : List Place) : (∀ p ∈ xs, Covers p q → p = q) ∨
        ∃ p ∈ xs, Covers p q ∧ p ≠ q := by
      induction xs with
      | nil => exact .inl (by simp)
      | cons p xs ind =>
        rcases ind with all | ⟨y,my,h,ne⟩
        · cases t : covers p q with
          | true =>
            by_cases eq : p = q
            · exact .inl (List.forall_mem_cons.mpr ⟨fun _ => eq,all⟩)
            · exact .inr ⟨p,List.mem_cons_self,(covered ..).mp t,eq⟩
          | false =>
            refine .inl (List.forall_mem_cons.mpr ⟨fun c => ?_,all⟩)
            rw [(covered ..).mpr c] at t; cases t
        · exact .inr ⟨_,.tail _ my,h,ne⟩
    rcases either ps with all|⟨p,mp,c,ne⟩
    · exact ⟨q,⟨member,all⟩,self q⟩
    · obtain ⟨r,ok,b⟩ := ih p mp (Nat.lt_of_lt_of_le (shorter c ne) (Nat.lt_succ_iff.mp lt))
      exact ⟨r,ok,trans b c⟩

-- spec: elab.join
theorem unique (a : Root ps p) (b : Root ps q) (left : Covers p r) (right : Covers q r) :
    p = q :=
  (ordered left right).elim (b.2 p a.1) (fun c => (a.2 q b.1 c).symm)

-- spec: elab.join
theorem disjoint (a : Root ps p) (b : Root ps q) (ne : p ≠ q) : ¬Overlap p q :=
  fun h => ne (((JoinRegion.split ..).mp h).elim (b.2 p a.1) (fun c => (a.2 q b.1 c).symm))

-- spec: elab.join
def emit (order ps : List Place) := order.filter (selected ps)

-- spec: elab.join
inductive Lists (ps : List Place) : List Place → List Place → Prop where
  | done : Lists ps [] []
  | take : Root ps p → Lists ps xs ys → Lists ps (p::xs) (p::ys)
  | skip : ¬Root ps p → Lists ps xs ys → Lists ps (p::xs) ys

-- spec: elab.join
theorem emitted (order ps out : List Place) :
    emit order ps = out ↔ Lists ps order out := by
  constructor
  · rintro rfl
    induction order with
    | nil => exact .done
    | cons p xs ih =>
      rw [emit,List.filter_cons]; split
      · exact .take ((root ..).mp ‹_›) ih
      · next h => exact .skip (fun a => h ((root ..).mpr a)) ih
  · intro h
    induction h with
    | done => rfl
    | take h _ ih =>
      unfold emit at *
      rw [List.filter_cons,ite_eq_left ((root ..).mpr h),ih]
    | skip h _ ih =>
      unfold emit at *
      rw [List.filter_cons,ite_eq_right (fun a => h ((root ..).mp a)),ih]

-- spec: elab.join
def stage (order : List Place) : Stage (List Place) (List Place) Unit :=
  Stage.ofDecision (fun ps => Except.ok (ε := Unit) (emit order ps))
    (fun ps => Lists ps order) (by intro ps out; rw [Except.ok.injEq,emitted])

-- spec: elab.join
theorem every (all : ∀ p ∈ ps, p ∈ order) (m : q ∈ ps) :
    ∃ r ∈ emit order ps, Covers r q ∧ ∀ t ∈ emit order ps, Covers t q → t = r := by
  obtain ⟨r,h,c⟩ := exists_above m
  refine ⟨r,List.mem_filter.mpr ⟨all _ h.1,(root ..).mpr h⟩,c,?_⟩
  intro t mem d
  exact unique ((root ..).mp (List.mem_filter.mp mem).2) h d c

-- spec: elab.join
theorem independent (order : List Place) (same : ∀ p, p ∈ xs ↔ p ∈ ys) :
    emit order xs = emit order ys := by
  have eq : selected xs = selected ys := by
    funext p; apply Bool.eq_iff_iff.mpr
    simp only [root,Root,same]
  rw [emit,emit,eq]

end Reference.Validity.JoinCover
