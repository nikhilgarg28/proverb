import Std

/- Port of weakmemory/imm 4ca191b0, src/basic/{Events,Execution,Execution_eco}
   and src/imm/imm{_hb,_bob,_ppo,}.v. See IMM-LICENSE.md. Original IMM, not IMMs.
   Relations range over arbitrary event sets. No bounded unrolling or graph size. -/
namespace IMM
inductive Event where
  | init (loc : Nat)
  | step (agent index : Nat)
  deriving DecidableEq, Repr

def Event.tid : Event → Nat | .init _ => 0 | .step t _ => t
def Event.idx : Event → Nat | .init _ => 0 | .step _ i => i
def Event.real : Event → Prop | .init _ => False | .step .. => True

inductive Mode where
  | plain | relaxed | acquire | release | both | sc
  deriving DecidableEq, Repr
inductive Label where
  | read (exclusive : Bool) (order : Mode) (loc value : Nat)
  | write (xacq : Bool) (order : Mode) (loc value : Nat)
  | fence (order : Mode)
  deriving DecidableEq, Repr

def Label.loc : Label → Option Nat
  | .read _ _ l _ | .write _ _ l _ => some l
  | .fence _ => none
def Label.val : Label → Option Nat
  | .read _ _ _ v | .write _ _ _ v => some v
  | .fence _ => none
def Label.mode : Label → Mode
  | .read _ m .. | .write _ m .. | .fence m => m
def Label.reads : Label → Prop | .read .. => True | _ => False
def Label.writes : Label → Prop | .write .. => True | _ => False
def Label.fences : Label → Prop | .fence .. => True | _ => False
def Label.excl : Label → Prop | .read true .. => True | _ => False
def Label.strong : Label → Prop | .write true .. => True | _ => False

abbrev Rel := Event → Event → Prop
abbrev Pred := Event → Prop
def comp (r s : Rel) : Rel := fun a b => ∃ c, r a c ∧ s c b
def plus (r s : Rel) : Rel := fun a b => r a b ∨ s a b
def sub (r s : Rel) : Rel := fun a b => r a b ∧ ¬s a b
def inter (r s : Rel) : Rel := fun a b => r a b ∧ s a b
def opt (r : Rel) : Rel := fun a b => a = b ∨ r a b
def cut (p : Pred) : Rel := fun a b => a = b ∧ p a
def incl (r s : Rel) : Prop := ∀ ⦃a b⦄, r a b → s a b
def irr (r : Rel) := ∀ a, ¬r a a
inductive Path (r : Rel) : Rel where
  | one {x y} : r x y → Path r x y
  | more {x y z} : Path r x y → Path r y z → Path r x z
def acyclic (r : Rel) := irr (Path r)
infixr:67 " ⨾ " => IMM.comp
infixr:60 " ⊔ᵣ " => IMM.plus
infixr:70 " ∩ᵣ " => IMM.inter
infix:70 " ∖ᵣ " => IMM.sub

structure Graph where
  E : Pred
  threads : Nat → Prop
  lab : Event → Label
  rmw : Rel
  data : Rel
  addr : Rel
  ctrl : Rel
  casdep : Rel
  rf : Rel
  co : Rel

def before : Rel
  | _, .init _ => False
  | .init _, .step .. => True
  | .step t i, .step u j => t = u ∧ i < j

namespace Graph
variable (g : Graph)
def R (e : Event) := (g.lab e).reads
def W (e : Event) := (g.lab e).writes
def F (e : Event) := (g.lab e).fences
def Rex (e : Event) := (g.lab e).excl
def Wex (e : Event) := ∃ a, g.rmw a e
def Acq (e : Event) := (g.lab e).mode ∈ [Mode.acquire,.both,.sc]
def RelOrd (e : Event) := (g.lab e).mode ∈ [Mode.release,.both,.sc]
def SC (e : Event) := (g.lab e).mode = .sc
def same : Rel := fun a b => (g.lab a).loc = (g.lab b).loc
def sb : Rel := fun a b => g.E a ∧ g.E b ∧ before a b
def localSB := g.sb ∩ᵣ g.same
def fr : Rel := fun a b => ∃ w, g.rf w a ∧ g.co w b
def rfe := g.rf ∖ᵣ g.sb
def rfi := g.rf ∩ᵣ g.sb
def coe := g.co ∖ᵣ g.sb
def fre := g.fr ∖ᵣ g.sb
def detour := (g.coe ⨾ g.rfe) ∩ᵣ g.sb
def eco := g.rf ⊔ᵣ (g.co ⨾ opt g.rf) ⊔ᵣ (g.fr ⨾ opt g.rf)
-- Endpoint equalities in Wf are written as implications. The reverse inclusion
-- of a domain/range restriction into the unrestricted relation is automatic.
structure WF : Prop where
  index : ∀ {a b}, g.E a → g.E b → a ≠ b → a.tid = b.tid → a.real → a.idx ≠ b.idx
  dataSB : incl g.data g.sb
  dataD : ∀ {a b}, g.data a b → g.R a ∧ g.W b
  addrSB : incl g.addr g.sb
  addrD : ∀ {a b}, g.addr a b → g.R a ∧ (g.R b ∨ g.W b)
  ctrlSB : incl g.ctrl g.sb
  ctrlD : ∀ {a b}, g.ctrl a b → g.R a
  ctrlClosed : incl (g.ctrl ⨾ g.sb) g.ctrl
  rmwD : ∀ {a b}, g.rmw a b → g.R a ∧ g.W b
  rmwLoc : incl g.rmw g.same
  rmwImm : ∀ {a b}, g.rmw a b → g.sb a b ∧ ¬(g.sb ⨾ g.sb) a b
  rfE : ∀ {a b}, g.rf a b → g.E a ∧ g.E b
  rfD : ∀ {a b}, g.rf a b → g.W a ∧ g.R b
  rfLoc : incl g.rf g.same
  rfVal : ∀ {a b}, g.rf a b → (g.lab a).val = (g.lab b).val
  rfUnique : ∀ {a b c}, g.rf a c → g.rf b c → a = b
  coE : ∀ {a b}, g.co a b → g.E a ∧ g.E b
  coD : ∀ {a b}, g.co a b → g.W a ∧ g.W b
  coLoc : incl g.co g.same
  coTrans : ∀ {a b c}, g.co a b → g.co b c → g.co a c
  coTotal : ∀ {a b}, g.E a → g.W a → g.E b → g.W b → g.same a b → a ≠ b →
    g.co a b ∨ g.co b a
  coIrr : irr g.co
  init : ∀ {a x}, g.E a → (g.lab a).loc = some x → g.E (.init x)
  initLab : ∀ x, g.lab (.init x) = .write false .plain x 0
  casSB : incl g.casdep g.sb
  casD : ∀ {a b}, g.casdep a b → g.R a ∧ g.Rex b
  thread : ∀ {a}, g.E a → g.threads a.tid

def rs := cut g.W ⨾ ((g.localSB ⨾ cut g.W) ⊔ᵣ opt (Path (opt g.localSB ⨾ g.rf ⨾ g.rmw)))
def release := cut g.RelOrd ⨾ opt (cut g.F ⨾ g.sb) ⨾ g.rs
def sw := g.release ⨾ (g.rfi ⊔ᵣ (opt g.localSB ⨾ g.rfe)) ⨾ opt (g.sb ⨾ cut g.F) ⨾ cut g.Acq
def hb := Path (g.sb ⊔ᵣ g.sw)
def fwbob :=
  (g.sb ⨾ cut fun a => g.W a ∧ g.RelOrd a) ⊔ᵣ
  (cut (fun a => g.W a ∧ g.RelOrd a) ⨾ g.localSB ⨾ cut g.W) ⊔ᵣ
  (g.sb ⨾ cut fun a => g.F a ∧ (g.Acq a ∨ g.RelOrd a)) ⊔ᵣ
  (cut (fun a => g.F a ∧ (g.Acq a ∨ g.RelOrd a)) ⨾ g.sb)
def bob := g.fwbob ⊔ᵣ (cut (fun a => g.R a ∧ g.Acq a) ⨾ g.sb)
def dep := g.data ⊔ᵣ g.ctrl ⊔ᵣ (g.addr ⨾ opt g.sb) ⊔ᵣ g.rfi ⊔ᵣ
  (g.rmw ⨾ opt g.sb) ⊔ᵣ (cut g.Rex ⨾ g.sb) ⊔ᵣ g.casdep
def ppo := cut g.R ⨾ Path g.dep ⨾ cut g.W
def arInt := g.bob ⊔ᵣ g.ppo ⊔ᵣ g.detour ⊔ᵣ
  (cut (fun a => g.Wex a ∧ (g.lab a).strong) ⨾ g.sb ⨾ cut g.W) ⊔ᵣ
  (cut g.Wex ⨾ g.rfi ⨾ cut (fun a => g.R a ∧ g.Acq a))
def scb := g.sb ⊔ᵣ ((g.sb ∖ᵣ g.same) ⨾ g.hb ⨾ (g.sb ∖ᵣ g.same)) ⊔ᵣ
  (g.hb ∩ᵣ g.same) ⊔ᵣ g.co ⊔ᵣ g.fr
def pscBase := cut g.SC ⨾ opt (cut g.F ⨾ g.hb) ⨾ g.scb ⨾ opt (g.hb ⨾ cut g.F) ⨾ cut g.SC
def scFence (a : Event) := g.F a ∧ g.SC a
def pscF := cut g.scFence ⨾ g.hb ⨾ opt (g.eco ⨾ g.hb) ⨾ cut g.scFence
def psc := cut g.scFence ⨾ g.hb ⨾ g.eco ⨾ g.hb ⨾ cut g.scFence
def ar := g.psc ⊔ᵣ g.rfe ⊔ᵣ g.arInt

structure Consistent : Prop where
  complete : ∀ {a}, g.E a → g.R a → ∃ w, g.rf w a
  coherence : irr (g.hb ⨾ g.eco)
  external : acyclic g.ar
  sc : acyclic (g.pscF ⊔ᵣ g.pscBase)
  atomicity : ∀ {r w}, g.rmw r w → ¬ (g.fre ⨾ g.coe) r w

structure Legal : Prop extends g.WF, g.Consistent
end Graph
end IMM
