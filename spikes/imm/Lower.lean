import Serial
import Laws

/- Translation validation for a closed SC discipline. The target here models
   expanded memory events, including both halves of a successful RMW. -/
namespace IMM.Lowering
inductive Action where
  | load (loc value : Nat)
  | store (loc value : Nat)
  | barrier
  deriving Repr, DecidableEq

def lower : Label → Action
  | .read _ _ x v => .load x v
  | .write _ _ x v => .store x v
  | .fence _ => .barrier

def Action.loc : Action → Option Nat
  | .load x _ | .store x _ => some x
  | .barrier => none
def Action.val : Action → Option Nat
  | .load _ v | .store _ v => some v
  | .barrier => none
def Action.isLoad : Action → Prop | .load .. => True | _ => False
def Action.isStore : Action → Prop | .store .. => True | _ => False

@[simp] theorem loc (l : Label) : (lower l).loc = l.loc := by cases l <;> rfl
@[simp] theorem val (l : Label) : (lower l).val = l.val := by cases l <;> rfl
@[simp] theorem rd (l : Label) : (lower l).isLoad = l.reads := by cases l <;> rfl
@[simp] theorem wr (l : Label) : (lower l).isStore = l.writes := by cases l <;> rfl

-- Source shape is a static obligation. Neither rf nor co is supplied by the client.
structure Skeleton where
  events : Pred
  labels : Event → Label
  rmw : Rel
  data : Rel
  addr : Rel
  ctrl : Rel
  casdep : Rel

namespace Skeleton
variable (p : Skeleton)
def emit (a : Event) := lower (p.labels a)
def sb : Rel := fun a b => p.events a ∧ p.events b ∧ before a b
structure WellFormed : Prop where
  live : ∀ {t i}, p.events (.step t i) → t ≠ 0
  init : ∀ {a x}, p.events a → (p.labels a).loc = some x → p.events (.init x)
  zero : ∀ x, p.labels (.init x) = .write false .plain x 0
  data : ∀ {a b}, p.data a b → p.sb a b ∧ (p.labels a).reads ∧ (p.labels b).writes
  addr : ∀ {a b}, p.addr a b → p.sb a b ∧ (p.labels a).reads ∧
    ((p.labels b).reads ∨ (p.labels b).writes)
  ctrl : ∀ {a b}, p.ctrl a b → p.sb a b ∧ (p.labels a).reads
  closed : incl (p.ctrl ⨾ p.sb) p.ctrl
  rmw : ∀ {a b}, p.rmw a b → p.sb a b ∧ ¬(p.sb ⨾ p.sb) a b
  pair : ∀ {a b}, p.rmw a b → (p.labels a).reads ∧ (p.labels b).writes ∧
    (p.labels a).loc = (p.labels b).loc
  cas : ∀ {a b}, p.casdep a b → p.sb a b ∧ (p.labels a).reads ∧ (p.labels b).excl

-- A scheduling certificate for an execution of the all-seq_cst target.
-- Total order on the executed events. The origin of each observed value
-- is the latest preceding store. No other event can split a fused operation.
structure Run (rank : Rank) (src : Event → Event) : Prop where
  injective : ∀ {a b}, p.events a → p.events b → rank a = rank b → a = b
  program : Adv rank p.sb
  read : ∀ {r}, p.events r → (p.emit r).isLoad →
    p.events (src r) ∧ (p.emit (src r)).isStore ∧
    (p.emit (src r)).loc = (p.emit r).loc ∧ (p.emit (src r)).val = (p.emit r).val ∧
    rank (src r) < rank r
  latest : ∀ {r w}, p.events r → (p.emit r).isLoad → p.events w → (p.emit w).isStore →
    (p.emit w).loc = (p.emit r).loc → rank w < rank r → rank w ≤ rank (src r)
  fused : ∀ {r w}, p.rmw r w → rank w = rank r + 1

def graph (k : Rank) (src : Event → Event) : Graph where
  E := p.events
  threads := fun t => ∃ e, p.events e ∧ e.tid = t
  lab := p.labels
  rmw := p.rmw
  data := p.data
  addr := p.addr
  ctrl := p.ctrl
  casdep := p.casdep
  rf := fun w r => p.events r ∧ (p.labels r).reads ∧ src r = w
  co := fun a b => p.events a ∧ (p.labels a).writes ∧ p.events b ∧ (p.labels b).writes ∧
    (p.labels a).loc = (p.labels b).loc ∧ k a < k b

variable {p} {k : Rank} {src : Event → Event}
theorem readInfo (run : p.Run k src) {a b} (rf : (p.graph k src).rf a b) :
    p.events a ∧ (p.labels a).writes ∧ (p.labels a).loc = (p.labels b).loc ∧
    (p.labels a).val = (p.labels b).val ∧ k a < k b := by
  obtain ⟨h,r,rfl⟩ := rf
  simpa only [emit,wr,loc,val] using run.read h (by simpa only [emit,rd] using r)

theorem structureOK (wf : p.WellFormed) (run : p.Run k src) : (p.graph k src).WF where
  index := by
    rintro (_|⟨t,i⟩) (_|⟨u,j⟩) ha _ ne eq real e
    · exact real.elim
    · exact real.elim
    · exact wf.live ha eq
    · change t = u at eq; change i = j at e
      exact ne (by rw [eq,e])
  dataSB := fun _ _ h => (wf.data h).1
  dataD := fun h => (wf.data h).2
  addrSB := fun _ _ h => (wf.addr h).1
  addrD := fun h => (wf.addr h).2
  ctrlSB := fun _ _ h => (wf.ctrl h).1
  ctrlD := fun h => (wf.ctrl h).2
  ctrlClosed := wf.closed
  rmwD := fun h => ⟨(wf.pair h).1,(wf.pair h).2.1⟩
  rmwLoc := fun _ _ h => (wf.pair h).2.2
  rmwImm := fun h => wf.rmw h
  rfE := fun h => ⟨(readInfo run h).1,h.1⟩
  rfD := fun h => ⟨(readInfo run h).2.1,h.2.1⟩
  rfLoc := fun _ _ h => (readInfo run h).2.2.1
  rfVal := fun h => (readInfo run h).2.2.2.1
  rfUnique := fun h j => h.2.2.symm.trans j.2.2
  coE := fun h => ⟨h.1,h.2.2.1⟩
  coD := fun h => ⟨h.2.1,h.2.2.2.1⟩
  coLoc := fun _ _ h => h.2.2.2.2.1
  coTrans := fun h j => ⟨h.1,h.2.1,j.2.2.1,j.2.2.2.1,h.2.2.2.2.1.trans j.2.2.2.2.1,
    Nat.lt_trans h.2.2.2.2.2 j.2.2.2.2.2⟩
  coTotal := by
    intro a b ha wa hb wb same ne
    have n : k a ≠ k b := fun h => ne (run.injective ha hb h)
    rcases Nat.lt_or_gt_of_ne n with h|h
    · exact .inl ⟨ha,wa,hb,wb,same,h⟩
    exact .inr ⟨hb,wb,ha,wa,Eq.symm same,h⟩
  coIrr := fun _ h => Nat.lt_irrefl _ h.2.2.2.2.2
  init := fun h e => wf.init h e
  initLab := wf.zero
  casSB := fun _ _ h => (wf.cas h).1
  casD := fun h => (wf.cas h).2
  thread := fun {a} h => ⟨a,h,rfl⟩

theorem refines (wf : p.WellFormed) (run : p.Run k src) : (p.graph k src).Legal := by
  apply Graph.serial (structureOK wf run) run.program
  · exact fun _ _ h => (readInfo run h).2.2.2.2
  · exact fun _ _ h => h.2.2.2.2.2
  · rintro r w ⟨_,⟨hr,rd',rfl⟩,_,_,hw,ww,l,lt⟩
    have rel := (run.read hr (by simpa only [emit,rd] using rd')).2.2.1
    simp only [emit,loc] at rel
    by_cases h : k w < k r
    · have le := run.latest hr (by simpa only [emit,rd] using rd') hw
        (by simpa only [emit,wr] using ww) (by simpa only [emit,loc] using l.symm.trans rel) h
      omega
    have ne : k w ≠ k r := by
      intro e
      have eq := run.injective hw hr e
      subst w; cases lab : p.labels r <;> simp [lab,Label.reads,Label.writes] at rd' ww
    omega
  · exact fun {r} h rd' => ⟨src r,h,rd',rfl⟩
  · intro r w x pair _ _ _ a b
    have := run.fused pair
    omega
end Skeleton
end IMM.Lowering
