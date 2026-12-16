import IMM
namespace IMM.Graph
variable {g : Graph} {a b c d x y w u r t : Event}

theorem sbHB (ab : g.sb a b) : g.hb a b := .one (.inl ab)

theorem rfLink (h : g.rf a b) : (g.rfi ⊔ᵣ (opt g.localSB ⨾ g.rfe)) a b := by
  by_cases s : g.sb a b
  · exact .inl ⟨h,s⟩
  · exact .inr ⟨a,.inl rfl,h,s⟩

theorem rsStart (hw : g.W w) : g.rs w w :=
  ⟨w,⟨rfl,hw⟩,.inr (.inl rfl)⟩

theorem sync (rel : g.RelOrd a) (chain : g.rs a w)
    (rf : g.rf w b) (acq : g.Acq b) : g.hb a b :=
  .one (.inr ⟨w,⟨a,⟨rfl,rel⟩,a,.inl rfl,chain⟩, b,rfLink rf,b,.inl rfl,rfl,acq⟩)

theorem direct (wf : g.WF) (rel : g.RelOrd a) (rf : g.rf a b) (acq : g.Acq b) :
    g.hb a b := sync rel (rsStart (wf.rfD rf).1) rf acq

theorem fences (wf : g.WF) (f : g.F a) (rel : g.RelOrd a) (aw : g.sb a w)
    (rf : g.rf w r) (rb : g.sb r b) (k : g.F b) (acq : g.Acq b) : g.hb a b :=
  .one (.inr ⟨w,⟨a,⟨rfl,rel⟩,w,.inr ⟨a,⟨rfl,f⟩,aw⟩,rsStart (wf.rfD rf).1⟩,
    r,rfLink rf,b,.inr ⟨b,rb,rfl,k⟩,rfl,acq⟩)

theorem releaseRMW (wf : g.WF) (rel : g.RelOrd a) (read : g.rf a r) (rmw : g.rmw r w)
    (rf : g.rf w b) (acq : g.Acq b) : g.hb a b :=
  sync rel ⟨a,⟨rfl,(wf.rfD read).1⟩,.inr (.inr
    (.one ⟨a,.inl rfl,r,read,rmw⟩))⟩ rf acq

theorem noOlder (ok : g.Consistent) (edge : g.hb w r) (rf : g.rf u r) :
    ¬g.co u w := by
  intro uw
  exact ok.coherence w ⟨r,edge,.inr (.inr ⟨w,⟨u,rf,uw⟩,.inl rfl⟩)⟩

theorem publication (ok : g.Legal) (ab : g.sb a b) (rel : g.RelOrd b)
    (rf : g.rf b c) (acq : g.Acq c) (cd : g.sb c d) (src : g.rf u d) :
    ¬g.co u a :=
  noOlder ok.toConsistent (.more (sbHB ab)
    (.more (direct ok.toWF rel rf acq) (sbHB cd))) src

-- All writes to the location must be covered by the hypothesis, including
-- writes from an unrelated thread. This is a client obligation, not a new axiom.
theorem latest (ok : g.Legal) (hw : g.E w) (ww : g.W w) (hr : g.E r) (rr : g.R r)
    (same : g.same w r) (edge : g.hb w r)
    (last : ∀ v, g.co w v → g.hb r v) :
    g.rf w r ∧ (g.lab w).val = (g.lab r).val := by
  obtain ⟨v,rf⟩ := ok.complete hr rr
  have vs : g.same w v := Eq.trans same (Eq.symm (ok.rfLoc rf))
  by_cases e : w = v
  · subst v; exact ⟨rf,ok.rfVal rf⟩
  rcases ok.coTotal hw ww (ok.rfE rf).1 (ok.rfD rf).1 vs e with h|h
  · exact (ok.coherence r ⟨v,last v h,.inl rf⟩).elim
  · exact (noOlder ok.toConsistent edge rf h).elim

-- No two successful exchanges in distinct agents can take the same write.
theorem oneWinner (ok : g.Legal) (left : g.rf w a) (right : g.rf w b)
    (ma : g.rmw a c) (mb : g.rmw b d)
    (diff : c ≠ d) (ad : ¬g.sb a d) (bc : ¬g.sb b c)
    (cd : ¬g.sb c d) (dc : ¬g.sb d c) : False := by
  have s : g.same c d := Eq.trans (Eq.symm (ok.rmwLoc ma))
    (Eq.trans (Eq.symm (ok.rfLoc left)) (Eq.trans (ok.rfLoc right) (ok.rmwLoc mb)))
  have prior : ∀ {i j}, g.rf w i → g.rmw i j → g.co w j := by
    intro i j src pair
    have neq : w ≠ j := by
      intro e; subst j
      exact ok.coherence i ⟨w,sbHB (ok.rmwImm pair).1,.inl src⟩
    rcases ok.coTotal (ok.rfE src).1 (ok.rfD src).1 (ok.rmwImm pair).1.2.1
        (ok.rmwD pair).2 (Eq.trans (ok.rfLoc src) (ok.rmwLoc pair)) neq with h|h
    · exact h
    · exact (ok.coherence i ⟨j,sbHB (ok.rmwImm pair).1,.inr (.inl ⟨w,h,.inr src⟩)⟩).elim
  rcases ok.coTotal (ok.rmwImm ma).1.2.1 (ok.rmwD ma).2 (ok.rmwImm mb).1.2.1
      (ok.rmwD mb).2 s diff with h|h
  · exact ok.atomicity mb ⟨c,⟨⟨w,right,prior left ma⟩,bc⟩,h,cd⟩
  · exact ok.atomicity ma ⟨d,⟨⟨w,left,prior right mb⟩,ad⟩,h,dc⟩

theorem depAr (wf : g.WF) (h : g.data a b) : g.ar a b :=
  .inr (.inr (.inr (.inl ⟨a,⟨rfl,(wf.dataD h).1⟩,b,.one (.inl h),rfl,(wf.dataD h).2⟩)))

theorem dependentLB (ok : g.Legal) (ab : g.data a b) (bc : g.rfe b c)
    (cd : g.data c d) (da : g.rfe d a) : False :=
  ok.external a (.more (.one (depAr ok.toWF ab)) (.more (.one (.inr (.inl bc)))
    (.more (.one (depAr ok.toWF cd)) (.one (.inr (.inl da))))))

-- Plain SC loads/stores still rule out the cycle after both data edges disappear.
theorem scLB (ok : g.Consistent) (sa : g.SC a) (sc : g.SC c)
    (ab : g.sb a b) (bc : g.rfe b c) (cd : g.sb c d) (da : g.rfe d a)
    (wf : g.WF) : False := by
  have ra : ∀ e, g.SC e → g.Acq e ∧ g.RelOrd e := by
    intro e eq; unfold SC at eq; simp [Acq, RelOrd, eq]
  have bobAr : ∀ {i j}, g.Acq i → g.R i → g.sb i j → g.ar i j := by
    intro i j acq rd sbh
    exact .inr (.inr (.inl (.inr ⟨i,⟨rfl,rd,acq⟩,sbh⟩)))
  exact ok.external a (.more (.one (bobAr (ra a sa).1 (wf.rfD da.1).2 ab))
    (.more (.one (.inr (.inl bc))) (.more (.one (bobAr (ra c sc).1 (wf.rfD bc.1).2 cd))
      (.one (.inr (.inl da))))))
end IMM.Graph
