import Reference.Validity.PeriodTake

/-! A permission entry belongs to a key, not to each syntactic occurrence of that key. The caller supplies the results of ordinary permission search and of the drops for the whole head. This stage selects one source per key and preserves the association. -/
namespace Reference.Validity.PeriodPayments
open AliasKeys PeriodTake

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
abbrev Payment := Owner × Source

variable (before : Before) (after : After)

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
def pay (k : Owner) := Prod.mk k <$> take (before k) (after k)

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
def Pays (k : Owner) (p : Payment) := p.1 = k ∧ Due (before k) (after k) p.2

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
theorem paid (k : Owner) (p : Payment) :
    pay before after k = .ok p ↔ Pays before after k p := by
  rw [pay,map_ok]
  simp only [taken]
  constructor
  · rintro ⟨_,h,rfl⟩; exact ⟨rfl,h⟩
  · rintro ⟨eq,h⟩; exact ⟨_,h,by rw [← eq]⟩

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
def settle (ks : List Owner) := ks.mapM (pay before after)

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
theorem settled (ks : List Owner) (ps : List Payment) :
    settle before after ks = .ok ps ↔ Each (Pays before after) ks ps :=
  traverse _ _ _ (fun k _ => paid before after k) ps

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
def stage := Stage.ofDecision (settle before after) (Each (Pays before after)) (settled before after)

variable {before after}

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
theorem keys (h : Each (Pays before after) ks ps) :
    ps.map Prod.fst = ks ∧ ∀ p ∈ ps, Due (before p.1) (after p.1) p.2 := by
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | cons eq _ ih =>
    rw [List.map_cons,List.forall_mem_cons,eq.1,ih.1]
    exact ⟨rfl,eq.2,ih.2⟩

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
theorem complete (ks : List Owner) :
    (∃ ps, Each (Pays before after) ks ps) ↔
      ∀ k ∈ ks, ¬(early (before k) = none ∧ after k = none) := by
  constructor
  · rintro ⟨ps,h⟩ k m bad
    rw [← (keys h).1,List.mem_map] at m
    obtain ⟨p,mem,rfl⟩ := m
    exact (PeriodTake.stage _).exclusive ((keys h).2 p mem)
      ((Stage.errors ..).mp ((missing ..).mpr bad))
  · induction ks with
    | nil => exact fun _ => ⟨[],.nil⟩
    | cons k ks ih =>
      intro all
      obtain ⟨a,r⟩ := List.forall_mem_cons.mp all
      obtain ⟨ps,t⟩ := ih r
      rcases (PeriodTake.stage (before k)).total (after k) with ⟨src,ok⟩ | ⟨⟨⟩,bad⟩
      · exact ⟨(k,src)::ps,.cons ⟨rfl,ok⟩ t⟩
      · exact (a ((missing ..).mp ((Stage.errors ..).mpr bad))).elim

-- spec: ops.using.deed ops.using.period.one ops.using.order elab.hold
theorem one (xs : List Component)
    (h : Each (Pays before after) (groups xs) ps) :
    (ps.map Prod.fst).Nodup ∧
    ∀ k, k ∈ groups xs ↔ ∃ src, (k,src) ∈ ps := by
  refine ⟨(keys h).1.symm ▸ (once xs).1,fun k => ?_⟩
  rw [← (keys h).1,List.mem_map]
  constructor
  · rintro ⟨⟨_,s⟩,m,rfl⟩; exact ⟨s,m⟩
  · rintro ⟨s,m⟩; exact ⟨_,m,rfl⟩

end Reference.Validity.PeriodPayments
