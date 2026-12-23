import Lower
/- Two threads each load one location and store (v | 1) & 1 to the other.
   A complete witness for both reads returning one after constant folding. -/
namespace IMM.Fold
open Event
abbrev a := step 1 0
abbrev b := step 1 1
abbrev c := step 2 0
abbrev d := step 2 1
abbrev x := init 0
abbrev y := init 1

def active (e : Event) := e = a ∨ e = b ∨ e = c ∨ e = d ∨ e = x ∨ e = y
def label : Event → Label
  | .init l => .write false .plain l 0
  | .step 1 0 => .read false .relaxed 0 1
  | .step 1 1 => .write false .relaxed 1 1
  | .step 2 0 => .read false .relaxed 1 1
  | .step 2 1 => .write false .relaxed 0 1
  | _ => .fence .plain
def dead : Rel := fun _ _ => False
def exampleGraph (dep : Bool) : Graph where
  E := active
  threads := fun t => t = 0 ∨ t = 1 ∨ t = 2
  lab := label
  rmw := dead
  ctrl := dead
  addr := dead
  data := fun i j => dep ∧ (i = a ∧ j = b ∨ i = c ∧ j = d)
  casdep := dead
  co := fun i j => (i = x ∧ j = d) ∨ (i = y ∧ j = b)
  rf := fun i j => (i = b ∧ j = c) ∨ (i = d ∧ j = a)

theorem foldValue (v : BitVec 32) : ((v ||| 1) &&& 1) = 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (v.getLsbD i) <;> cases ((1 : BitVec 32).getLsbD i) <;> rfl

theorem sourceForbidden : ¬(exampleGraph true).Legal := by
  intro ok
  exact Graph.dependentLB (a := a) (b := b) (c := c) (d := d) ok
    ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨.inl ⟨rfl,rfl⟩,fun h => (by decide : (1:Nat) ≠ 2) h.2.2.1⟩
    ⟨rfl,.inr ⟨rfl,rfl⟩⟩ ⟨.inr ⟨rfl,rfl⟩,fun h => (by decide : (2:Nat) ≠ 1) h.2.2.1⟩

abbrev G := exampleGraph false
set_option maxHeartbeats 2000000
theorem wf : G.WF where
  index := by
    intro i j hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [a,b,c,d,x,y,tid,idx,real]
  dataSB := fun _ _ h => (Bool.false_ne_true h.1).elim
  dataD := fun h => (Bool.false_ne_true h.1).elim
  addrSB := fun _ _ h => False.elim h
  addrD := fun h => False.elim h
  ctrlSB := fun _ _ h => False.elim h
  ctrlD := fun h => False.elim h
  ctrlClosed := fun _ _ h => h.choose_spec.1
  rmwD := fun h => False.elim h
  rmwLoc := fun _ _ h => False.elim h
  rmwImm := fun h => False.elim h
  rfE := by
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [G,exampleGraph,active]
  rfD := by rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨trivial,trivial⟩
  rfLoc := by rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  rfVal := by rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  rfUnique := by
    rintro i j k (⟨rfl,rfl⟩|⟨rfl,rfl⟩) h <;> simp [G,exampleGraph,a,b,c,d] at h <;> exact h.symm
  coE := by rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [G,exampleGraph,active]
  coD := by rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨trivial,trivial⟩
  coLoc := by rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  coTrans := by
    rintro i j k (⟨rfl,rfl⟩|⟨rfl,rfl⟩) h <;> simp [G,exampleGraph,x,y,b,d] at h
  coTotal := by
    intro i j hi wi hj wj loc ne
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp_all [Graph.same,Graph.W,G,exampleGraph,label,Label.writes,Label.loc,a,b,c,d,x,y]
  coIrr := by rintro i (⟨rfl,h⟩|⟨rfl,h⟩) <;> cases h
  init := by
    intro i l hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [G,exampleGraph,label,Label.loc,active,a,b,c,d,x,y] <;> grind
  initLab := fun _ => rfl
  casSB := fun _ _ h => False.elim h
  casD := fun h => False.elim h
  thread := by
    intro i h
    change i.tid = 0 ∨ i.tid = 1 ∨ i.tid = 2
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem notRel (i : Event) : ¬G.RelOrd i ∧ ¬G.Acq i ∧ ¬G.SC i ∧ ¬G.Rex i := by
  simp only [Graph.RelOrd, Graph.Acq, Graph.SC, Graph.Rex, G, exampleGraph]
  unfold label; split <;> simp [Label.mode,Label.excl]

theorem noFR {i j} (h : G.fr i j) : False := by
  obtain ⟨k,rf,co⟩ := h
  rcases rf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [G,exampleGraph,b,d,x,y] at co

theorem externalRF {i j} (h : G.rf i j) : ¬ G.sb i j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Graph.sb,b,d,c,a,before]

theorem noDep {i j} (h : G.dep i j) : False := by
  rcases h with h|h|⟨_,h,_⟩|⟨rf,s⟩|⟨_,h,_⟩|⟨_,⟨_,ex⟩,_⟩|h
  · exact Bool.false_ne_true h.1
  · exact h
  · exact h
  · exact externalRF rf s
  · exact h
  · exact (notRel _).2.2.2 ex
  · exact h

theorem impossible {r : Rel} (h : ∀ {i j}, r i j → False) {i j} (p : Path r i j) :
    False := by
  induction p with
  | one e => exact h e
  | more _ _ ih _ => exact ih

theorem onlyRF {i j} (h : G.ar i j) : G.rf i j := by
  rcases h with ⟨_,⟨_,_,sc⟩,_⟩|h|h
  · exact ((notRel _).2.2.1 sc).elim
  · exact h.1
  rcases h with (h|⟨_,⟨_,_,ac⟩,_⟩)|⟨_,_,_,path,_⟩|⟨⟨_,⟨co,ns⟩,_⟩,_⟩|⟨_,⟨_,⟨⟨_,rmw⟩,_⟩⟩,_⟩|⟨_,⟨_,⟨_,rmw⟩⟩,_⟩
  · rcases h with ⟨_,_,_,_,rel⟩|⟨_,⟨_,_,rel⟩,_⟩|⟨_,_,_,_,ac|rel⟩|⟨_,⟨_,_,ac|rel⟩,_⟩ <;>
      first | exact ((notRel _).1 rel).elim | exact ((notRel _).2.1 ac).elim
  · exact ((notRel _).2.1 ac).elim
  · exact (impossible noDep path).elim
  · apply False.elim; apply ns
    have E := wf.coE co
    refine ⟨E.1,E.2,?_⟩
    rcases co with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> trivial
  · exact False.elim rmw
  · exact False.elim rmw

theorem hbSB {i j} (h : G.hb i j) : G.sb i j := by
  induction h with
  | one h =>
    rcases h with s|⟨_,⟨_,⟨_,rel⟩,_⟩,_⟩
    · exact s
    exact ((notRel _).1 rel).elim
  | @more i j k _ _ ih jh =>
    refine ⟨ih.1,jh.2.1,?_⟩
    have e := ih.2.2
    have f := jh.2.2
    cases i <;> cases j <;> cases k <;> simp [before] at * <;> omega

theorem optimizedAllowed : G.Legal := by
  refine ⟨wf,?_,?_,?_,?_,fun h => False.elim h⟩
  · intro i hi rd
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨d,.inr ⟨rfl,rfl⟩⟩
    · exact False.elim rd
    · exact ⟨b,.inl ⟨rfl,rfl⟩⟩
    all_goals exact False.elim rd
  · rintro i ⟨j,h,e⟩
    have sb := (hbSB h).2.2
    rcases e with rf|⟨k,co,eq|rf⟩|⟨_,fr,_⟩
    · rcases rf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [before] at sb
    · subst k; rcases co with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases sb
    · rcases co with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [G,exampleGraph,b,d,a,c] at rf <;> subst i <;> cases sb
    · exact noFR fr
  · suffices Adv (fun i => if i = a ∨ i = c then 1 else 0) G.ar from this.acyc
    intro i j e
    rcases onlyRF e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · intro i p
    apply impossible (r := G.pscF ⊔ᵣ G.pscBase) _ p
    rintro u v (⟨_,⟨_,_,sc⟩,_⟩|⟨_,⟨_,sc⟩,_⟩) <;> exact (notRel _).2.2.1 sc
end IMM.Fold
