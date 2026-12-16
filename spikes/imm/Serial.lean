import IMM

/- Lifting a single serial order to ALL of the IMM consistency conditions.
   No restriction on the source dependency relations beyond WF. -/
namespace IMM
abbrev Rank := Event → Nat
def Adv (k : Rank) (r : Rel) := ∀ ⦃a b⦄, r a b → k a < k b
namespace Adv
variable {k : Rank} {r s : Rel}
theorem union (x : Adv k r) (y : Adv k s) : Adv k (r ⊔ᵣ s) := by
  intro a b e; exact Or.elim e (fun h => x h) (fun h => y h)
theorem seq (x : Adv k r) (y : Adv k s) : Adv k (r ⨾ s) := by
  rintro a b ⟨c,e,f⟩; exact Nat.lt_trans (x e) (y f)
theorem via (x : Adv k r) (h : incl s r) : Adv k s := fun _ _ e => x (h e)
theorem left (x : Adv k r) (p : Pred) : Adv k (cut p ⨾ r) := by
  rintro a b ⟨c,⟨rfl,_⟩,h⟩; exact x h
theorem right (x : Adv k r) (p : Pred) : Adv k (r ⨾ cut p) := by
  rintro a b ⟨c,h,rfl,_⟩; exact x h
theorem pre (x : Adv k r) (y : Adv k s) : Adv k (opt s ⨾ r) := by
  rintro a b ⟨c,rfl|h,e⟩
  · exact x e
  · exact Nat.lt_trans (y h) (x e)
theorem post (x : Adv k r) (y : Adv k s) : Adv k (r ⨾ opt s) := by
  rintro a b ⟨c,h,rfl|e⟩
  · exact x h
  · exact Nat.lt_trans (x h) (y e)
theorem path (x : Adv k r) : Adv k (Path r) := by
  intro a b e
  induction e with
  | one h => exact x h
  | more _ _ ih jh => exact Nat.lt_trans ih jh
theorem noLoop (x : Adv k r) : irr r := fun a h => Nat.lt_irrefl (k a) (x h)
theorem acyc (x : Adv k r) : acyclic r := x.path.noLoop
end Adv

namespace Graph
variable {g : Graph} {k : Rank}

theorem allDep (wf : g.WF) (s : Adv k g.sb) : Adv k g.arInt := by
  have sl : Adv k g.localSB := s.via fun _ _ h => h.1
  have rfi : Adv k g.rfi := s.via fun _ _ h => h.2
  have rm : Adv k g.rmw := s.via fun _ _ h => (wf.rmwImm h).1
  have dp : Adv k g.dep :=
    (s.via wf.dataSB).union ((s.via wf.ctrlSB).union (((s.via wf.addrSB).post s).union
      (rfi.union ((rm.post s).union ((s.left _).union (s.via wf.casSB))))))
  have fw : Adv k g.fwbob :=
    (s.right _).union (((sl.right _).left _).union ((s.right _).union (s.left _)))
  have dt : Adv k g.detour := s.via fun _ _ h => h.2
  exact (fw.union (s.left _)).union (((dp.path.right _).left _).union
    (dt.union (((s.right _).left _).union ((rfi.right _).left _))))

theorem allHB (wf : g.WF) (s : Adv k g.sb) (rf : Adv k g.rf) : Adv k g.hb := by
  have sl : Adv k g.localSB := s.via fun _ _ h => h.1
  have rm : Adv k g.rmw := s.via fun _ _ h => (wf.rmwImm h).1
  have chain := ((rf.seq rm).pre sl).path
  have link : Adv k (g.rfi ⊔ᵣ (opt g.localSB ⨾ g.rfe)) :=
    (rf.via fun _ _ h => h.1).union ((rf.via fun _ _ h => h.1).pre sl)
  have rs : ∀ {a b}, g.rs a b → k a ≤ k b := by
    rintro a b ⟨_,⟨rfl,_⟩,h⟩
    rcases h with h | h
    · exact Nat.le_of_lt ((sl.right _) h)
    rcases h with rfl|h
    · exact Nat.le_refl _
    exact Nat.le_of_lt (chain h)
  have sw' : Adv k g.sw := by
    rintro a b ⟨i,⟨_,⟨rfl,_⟩,j,pre,seq⟩,l,lk,t,post,eq,_⟩
    have lo : k a ≤ k j := by
      rcases pre with rfl|e
      · exact Nat.le_refl _
      exact Nat.le_of_lt ((s.left _) e)
    have hi : k l ≤ k t := by
      rcases post with rfl|e
      · exact Nat.le_refl _
      exact Nat.le_of_lt ((s.right _) e)
    rw [← eq]
    exact Nat.lt_of_le_of_lt (Nat.le_trans lo (rs seq)) (Nat.lt_of_lt_of_le (link lk) hi)
  exact (s.union sw').path

theorem allSC (s : Adv k g.sb) (c : Adv k g.co) (f : Adv k g.fr)
    (h : Adv k g.hb) (e : Adv k g.eco) : Adv k (g.pscF ⊔ᵣ g.pscBase) := by
  have n : Adv k (g.sb ∖ᵣ g.same) := s.via fun _ _ q => q.1
  have m : Adv k (g.hb ∩ᵣ g.same) := h.via fun _ _ q => q.1
  have b : Adv k g.scb := s.union ((n.seq (h.seq n)).union (m.union (c.union f)))
  have p : Adv k g.pscBase := by
    rintro a z ⟨_,⟨rfl,_⟩,i,p,j,q,_,r,rfl,_⟩
    exact ((b.pre (h.left _)).post (h.right _)) ⟨j,⟨i,p,q⟩,r⟩
  have u : Adv k g.pscF := by
    rintro a z ⟨_,⟨rfl,_⟩,i,x,_,y,rfl,_⟩
    exact (h.post (e.seq h)) ⟨i,x,y⟩
  exact u.union p

-- Sufficient condition derived from an SC read-last-write machine below.
theorem serial (wf : g.WF) (s : Adv k g.sb) (rf : Adv k g.rf) (co : Adv k g.co)
    (fr : Adv k g.fr) (total : ∀ {a}, g.E a → g.R a → ∃ w, g.rf w a)
    (indiv : ∀ {r w x}, g.rmw r w → g.W x → g.E x → g.same x w →
      k r < k x → k x < k w → False) : g.Legal := by
  have hb := allHB wf s rf
  have eco : Adv k g.eco := rf.union ((co.post rf).union (fr.post rf))
  have psc : Adv k g.psc := (hb.seq (eco.seq (hb.right _))).left _
  have ar : Adv k g.ar :=
    psc.union ((rf.via fun _ _ h => h.1).union (allDep wf s))
  refine ⟨wf, total, (hb.seq eco).noLoop, ar.acyc, (allSC s co fr hb eco).acyc, ?_⟩
  rintro r w pair ⟨x,h,j⟩
  exact indiv pair (wf.coD j.1).1 (wf.coE j.1).1 (wf.coLoc j.1) (fr h.1) (co j.1)
end Graph
end IMM
