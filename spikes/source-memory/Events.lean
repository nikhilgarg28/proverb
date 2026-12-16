import Safety
/- Link individual successful memory effects to event labels. These definitions
   check local observations. Event coverage is a separate program obligation. -/
namespace Safe
open Source IMM

def ReadOrder.mode : ReadOrder → Mode
  | .relaxed => .relaxed | .acquire => .acquire | .sc => .sc
def WriteOrder.mode : WriteOrder → Mode
  | .relaxed => .relaxed | .release => .release | .sc => .sc
def UpdateOrder.read : UpdateOrder → Mode
  | .acquire | .both => .acquire | .sc => .sc | _ => .relaxed
def UpdateOrder.write : UpdateOrder → Mode
  | .release | .both => .release | .sc => .sc | _ => .relaxed
def FenceOrder.mode : FenceOrder → Mode
  | .acquire => .acquire | .release => .release | .both => .both | .sc => .sc

def emitted (g : Graph) (i : Event) (l : Label) := i.real ∧ g.E i ∧ g.lab i = l
def single (g : Graph) (i : Event) (l : Label) :=
  emitted g i l ∧ (∀ j, ¬g.rmw i j) ∧ (∀ j, ¬g.rmw j i)
def updated (g : Graph) (i : Event) (k : Nat) (o : UpdateOrder) (old new : Word) :=
  emitted g i (.read true o.read k old.toNat) ∧
  ∃ j, g.rmw i j ∧ emitted g j (.write false o.write k new.toNat)

-- Allocation and freeing have no IMM event. A lifecycle proof is still
-- mandatory. Atomic initialization/retirement are exclusive here.
def matchesOp (g : Graph) (i : Event) (k : Nat) (reply : Word) : Op → Prop
  | .allocate | .free => reply = 0
  | .init v | .store v => reply = 0 ∧ single g i (.write false .plain k v.toNat)
  | .initAtomic v => reply = 0 ∧ single g i (.write false .relaxed k v.toNat)
  | .load | .take => single g i (.read false .plain k reply.toNat)
  | .takeAtomic => single g i (.read false .relaxed k reply.toNat)
  | .aload o => single g i (.read false o.mode k reply.toNat)
  | .astore o v => reply = 0 ∧ single g i (.write false o.mode k v.toNat)
  | .swap o v => updated g i k o reply v
  | .add o v => updated g i k o reply (reply + v)
  | .cas yes no expect desired => permitsFailure yes no ∧
      if reply = expect then updated g i k yes reply desired
      else single g i (.read true no.mode k reply.toNat)

def returnsRead : Op → Prop
  | .load | .take | .takeAtomic | .aload .. | .swap .. | .add .. | .cas .. => True
  | _ => False

theorem isRead {g i k v op} (e : matchesOp g i k v op) (h : returnsRead op) :
    ∃ x o, emitted g i (.read x o k v.toNat) := by
  cases op <;> simp [returnsRead] at h
  all_goals first | exact ⟨_,_,e.1⟩ | skip
  simp only [matchesOp] at e
  obtain ⟨_,e⟩ := e
  split at e <;> exact ⟨_,_,e.1⟩

theorem justifiedRead {p g i k v op} (h : allowed p g) (e : matchesOp g i k v op)
    (rd : returnsRead op) :
    ∃ w, g.E w ∧ g.W w ∧ g.rf w i ∧ (g.lab w).loc = some k ∧
      (g.lab w).val = some v.toNat ∧ ∀ w', g.rf w' i → w' = w := by
  obtain ⟨x,o,_,active,label⟩ := isRead e rd
  have read : g.R i := by rw [Graph.R,label]; trivial
  obtain ⟨w,rf⟩ := h.2.complete active read
  have loc : (g.lab w).loc = (g.lab i).loc := h.2.rfLoc rf
  have val : (g.lab w).val = (g.lab i).val := h.2.rfVal rf
  rw [label] at loc val
  exact ⟨w,(h.2.rfE rf).1,(h.2.rfD rf).1,rf,loc,val,fun _ t => h.2.rfUnique t rf⟩

theorem failedCAS {g i k v yes no expect desired} (neq : v ≠ expect)
    (e : matchesOp g i k v (.cas yes no expect desired)) : ∀ j, ¬g.rmw i j := by
  simp only [matchesOp,ite_eq_right neq] at e
  exact e.2.2.1

theorem distinctUpdates {p g i j k o o' x y old w} (ok : allowed p g)
    (a : updated g i k o old x) (b : updated g j k o' old y)
    (diff : i.tid ≠ j.tid) (l : g.rf w i) (r : g.rf w j) : False := by
  obtain ⟨_,c,u,_⟩ := a
  obtain ⟨_,d,v,_⟩ := b
  have sameThread : ∀ {s t}, s.real → g.sb s t → s.tid = t.tid := by
    rintro (_|⟨_,_⟩) (_|⟨_,_⟩) real h
    · contradiction
    · contradiction
    · exact False.elim h.2.2
    exact h.2.2.1
  have si := (ok.2.rmwImm u).1
  have sj := (ok.2.rmwImm v).1
  have real : ∀ {s t}, g.rmw s t → s.real := by
    intro s t h
    have hr : g.R s := (ok.2.rmwD h).1
    cases s with
    | step => trivial
    | init n =>
      rw [Graph.R,show g.lab (.init n) = _ from ok.2.initLab n] at hr
      exact hr
  have ic := sameThread (real u) si
  have jd := sameThread (real v) sj
  have rc : c.real := by cases c <;> first | trivial | exact False.elim si.2.2
  have rd : d.real := by cases d <;> first | trivial | exact False.elim sj.2.2
  apply Graph.oneWinner ok.2 l r u v
  · intro h; subst d; exact diff (ic.trans jd.symm)
  · exact fun h => diff ((sameThread (real u) h).trans jd.symm)
  · exact fun h => diff (ic.trans (sameThread (real v) h).symm)
  · exact fun h => diff (ic.trans ((sameThread rc h).trans jd.symm))
  exact fun h => diff (ic.trans ((sameThread rd h).symm.trans jd.symm))
end Safe
