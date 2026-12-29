import Std
/-! A finite resumption. A rule returns its updated state to its continuation.
Only Step can consume a node. No syntactic pass predicts the enabled rules.
The proof premise lets a stage use an existing judgment without deciding it. -/
namespace Reference.Shared

abbrev Enabled := String → Bool
def allRules : Enabled := fun _ => true
def withoutRule (tag : String) : Enabled := fun id => id != tag

inductive Stage where
  | typing | source | lower | core
  deriving DecidableEq, Repr

structure CheckResult where
  rule : String
  part : String
  passed : Bool
  deriving DecidableEq, Repr

structure Node where
  stage : Stage
  site : String
  rule : String
  otherRules : List String := []
  checks : List CheckResult := []
  deriving DecidableEq, Repr

def Node.at (stage : Stage) (site rule : String) : Node := ⟨stage,site,rule,[],[]⟩

inductive Gap where
  | unmodelled (reason : String)
  | disabled (rule : String)
  | silent (part : String)
  | modelError (reason : String)
  | conflict (part left right : String)
  deriving DecidableEq, Repr

inductive Work (α : Type) where
  | done (output : α)
  | advance (atNode : Node) (next : Work α)
  | evidence (atNode : Node) (required : Prop) (next : Work α)
  | reject (atNode : Node)
  | invalidCandidate (atNode : Node) (reason : String)
  | blocked (atNode : Node) (why : Gap)

-- Compose node-local rules by passing their successors directly. Binding
-- two pieces does not traverse or copy the first piece's entire trace.
structure Build (α : Type) where
  run : {β : Type} → Enabled → (α → Work β) → Work β

namespace Build
variable {α β : Type}

def done (a : α) : Build α := ⟨fun _ k => k a⟩
instance : Monad Build where
  pure := done
  bind w f := ⟨fun e k => w.run e (fun a => (f a).run e k)⟩

def act (n : Node) (v : α) : Build α := ⟨fun _ k => .advance n (k v)⟩
def reject (n : Node) : Build α := ⟨fun _ _ => .reject n⟩
def invalidCandidate (n : Node) (reason : String) : Build α :=
  ⟨fun _ _ => .invalidCandidate n reason⟩
def blocked (n : Node) (why : String) : Build α := ⟨fun _ _ => .blocked n (.unmodelled why)⟩
def evidence (n : Node) (p : Prop) (b : Build α) : Build α :=
  ⟨fun e k => .evidence n p (b.run e k)⟩
def test (n : Node) (b : Bool) : Build Unit :=
  if b then act n () else .reject n

end Build

namespace Work
variable {α : Type}
inductive Outcome (α : Type) where
  | accept (value : α)
  | reject (n : Node)
  | invalidCandidate (n : Node) (reason : String)
  | unspecified (n : Node) (why : Gap)

-- A blocked rule has no transition. A disabled rule cannot advance OR
-- reject. Its continuation is irrelevant, even when that contains a fault.
inductive Step (e : Enabled) : Work α → Except Node (Work α) → Prop
  | advance : e n.rule = true → Step e (.advance n k) (.ok k)
  | evidence : e n.rule = true → p → Step e (.evidence n p k) (.ok k)
  | reject : e n.rule = true → Step e (.reject n) (.error n)

def location : Work α → Option (Node × Gap)
  | .done _ | .invalidCandidate .. => none
  | .blocked n why => some (n,why)
  | .advance n _ | .reject n | .evidence n _ _ => some (n,.disabled n.rule)

inductive Walk (e : Enabled) : Work α → Outcome α → Prop
  | done : Walk e (.done a) (.accept a)
  | invalidCandidate : Walk e (.invalidCandidate n why) (.invalidCandidate n why)
  | next : Step e w (.ok k) → Walk e k out → Walk e w out
  | reject : Step e w (.error n) → Walk e w (.reject n)
  | stuck : location w = some (n,why) → (∀ t, ¬ Step e w t) →
      Walk e w (.unspecified n why)

theorem unspecified_iff {w : Work α} :
    Walk e w (.unspecified n why) ↔
      (∃ k, Step e w (.ok k) ∧ Walk e k (.unspecified n why)) ∨
      (location w = some (n,why) ∧ ∀ t, ¬ Step e w t) := by
  constructor
  · intro h
    cases h with
    | next a b => exact .inl ⟨_,a,b⟩
    | stuck a b => exact .inr ⟨a,b⟩
  · rintro (⟨_,a,b⟩|⟨a,b⟩)
    · exact .next a b
    · exact .stuck a b

theorem unique {w : Work α} (a : Walk e w r) (b : Walk e w s) : r = s := by
  induction a generalizing s with
  | done =>
    cases b with
    | done => rfl
    | stuck h _ => cases h
    | next h _ | reject h => cases h
  | invalidCandidate =>
    cases b with
    | invalidCandidate => rfl
    | stuck h _ => cases h
    | next h _ | reject h => cases h
  | stuck loc no =>
    cases b with
    | done | invalidCandidate => cases loc
    | next h _ | reject h => exact (no _ h).elim
    | stuck l _ => cases Option.some.inj (loc.symm.trans l); rfl
  | reject h =>
    cases b with
    | done | invalidCandidate => cases h
    | next g _ => cases h; cases g
    | reject g => cases h; cases g; rfl
    | stuck _ no => exact (no _ h).elim
  | next h _ ih =>
    cases b with
    | done | invalidCandidate => cases h
    | next g b => cases h <;> cases g <;> exact ih b
    | reject g => cases h <;> cases g
    | stuck _ no => exact (no _ h).elim

theorem total (e : Enabled) (w : Work α) : ∃ r, Walk e w r ∧ ∀ s, Walk e w s → s = r := by
  suffices ∃ r, Walk e w r by
    obtain ⟨_,p⟩ := this
    exact ⟨_,p,fun _ q => unique q p⟩
  induction w with
  | done => exact ⟨_,.done⟩
  | invalidCandidate => exact ⟨_,.invalidCandidate⟩
  | blocked => exact ⟨_,.stuck rfl (by intro t h; cases h)⟩
  | reject n =>
    by_cases en : e n.rule = true
    · exact ⟨_,.reject (.reject en)⟩
    · exact ⟨_,.stuck rfl (by intro t h; cases h; contradiction)⟩
  | advance n k ih =>
    by_cases en : e n.rule = true
    · obtain ⟨_,p⟩ := ih; exact ⟨_,.next (.advance en) p⟩
    · exact ⟨_,.stuck rfl (by intro t h; cases h; contradiction)⟩
  | evidence n p k ih =>
    by_cases en : e n.rule = true ∧ p
    · obtain ⟨_,q⟩ := ih; exact ⟨_,.next (.evidence en.1 en.2) q⟩
    · exact ⟨_,.stuck rfl (by intro t h; cases h; exact en ⟨by assumption, by assumption⟩)⟩

-- Search support. The list is obtained from executed transitions only.
-- A blocked node doesn't contribute a rule and neither does an unvisited tail.
def used : Work α → List String
  | .done _ | .blocked .. | .invalidCandidate .. => []
  | .advance n k | .evidence n _ k => n.rule :: used k
  | .reject n => [n.rule]

def checked : Work α → List CheckResult
  | .advance n k | .evidence n _ k => n.checks ++ checked k
  | .reject n | .blocked n _ | .invalidCandidate n _ => n.checks
  | .done _ => []

def Ready : Work α → Prop
  | .done _ | .reject _ | .blocked .. | .invalidCandidate .. => True
  | .advance _ k => Ready k
  | .evidence _ p k => p ∧ Ready k

-- Replay a certified trace with any subset of the rules. Its soundness
-- requires Ready, so an unsatisfied evidence premise cannot be skipped.
def replay (e : Enabled) : Work α → Outcome α
  | .done a => .accept a
  | .advance n k | .evidence n _ k =>
    if e n.rule then replay e k else .unspecified n (.disabled n.rule)
  | .reject n => if e n.rule then .reject n else .unspecified n (.disabled n.rule)
  | .blocked n why => .unspecified n why
  | .invalidCandidate n why => .invalidCandidate n why

def result (w : Work α) := replay allRules w

def thenDo (w : Work α) (k : α → Work β) : Work β :=
  match w with
  | .done a => k a
  | .advance n rest => .advance n (thenDo rest k)
  | .evidence n premise rest => .evidence n premise (thenDo rest k)
  | .reject n => .reject n
  | .blocked n why => .blocked n why
  | .invalidCandidate n why => .invalidCandidate n why

theorem thenDo_accept (w : Work α) (k : α → Work β) (enabled : Enabled)
    (h : (w.thenDo k).replay enabled = .accept out) :
    ∃ a, w.replay enabled = .accept a ∧ (k a).replay enabled = .accept out := by
  induction w with
  | done a => exact ⟨a,rfl,h⟩
  | reject => simp [thenDo, replay] at h; split at h <;> cases h
  | blocked | invalidCandidate => cases h
  | advance n rest ih =>
    simp only [thenDo, replay] at h
    split at h
    · obtain ⟨a,hr,ha⟩ := ih h
      exact ⟨a,by simp [replay, *],ha⟩
    · cases h
  | evidence n p rest ih =>
    simp only [thenDo, replay] at h
    split at h
    · obtain ⟨a,hr,ha⟩ := ih h
      exact ⟨a,by simp [replay, *],ha⟩
    · cases h

theorem thenDo_ready (w : Work α) (k : α → Work β) (enabled : Enabled)
    (got : w.replay enabled = .accept a) (ready : (w.thenDo k).Ready) :
    w.Ready ∧ (k a).Ready := by
  induction w with
  | done x =>
    cases got
    exact ⟨trivial,ready⟩
  | reject => simp [replay] at got; split at got <;> cases got
  | blocked | invalidCandidate => cases got
  | advance n rest ih =>
    simp only [replay] at got
    split at got
    · exact ih got ready
    · cases got
  | evidence n p rest ih =>
    simp only [replay] at got
    split at got
    · have all := ih got ready.2
      exact ⟨⟨ready.1,all.1⟩,all.2⟩
    · cases got

theorem derive {w : Work α} (h : Ready w) (e : Enabled) : Walk e w (replay e w) := by
  induction w with
  | done => exact .done
  | invalidCandidate => exact .invalidCandidate
  | blocked => exact .stuck rfl (by intro t s; cases s)
  | reject n =>
    rw [replay]; split
    · exact .reject (.reject ‹_›)
    · exact .stuck rfl (by intro t s; cases s; contradiction)
  | advance n k ih =>
    rw [replay]; split
    · exact .next (.advance ‹_›) (ih h)
    · exact .stuck rfl (by intro t s; cases s; contradiction)
  | evidence n p k ih =>
    rw [replay]; split
    · exact .next (.evidence ‹_› h.1) (ih h.2)
    · exact .stuck rfl (by intro t s; cases s; contradiction)

theorem remove_one {w : Work α} (ok : Ready w) (hit : tag ∈ used w) :
    ∃ n, n.rule = tag ∧ Walk (withoutRule tag) w (.unspecified n (.disabled tag)) := by
  induction w with
  | done | blocked | invalidCandidate => cases hit
  | reject n =>
    have eq : tag = n.rule := List.mem_singleton.mp hit
    subst tag
    exact ⟨n,rfl,.stuck rfl (by intro t h; cases h; simp [withoutRule] at *)⟩
  | advance n k ih =>
    by_cases eq : tag = n.rule
    · subst tag
      exact ⟨n,rfl,.stuck rfl (by intro t h; cases h; simp [withoutRule] at *)⟩
    obtain ⟨m,r,h⟩ := ih ok ((List.mem_cons.mp hit).resolve_left eq)
    exact ⟨m,r,.next (.advance (by simp [withoutRule, Ne.symm eq])) h⟩
  | evidence n p k ih =>
    by_cases eq : tag = n.rule
    · subst tag
      exact ⟨n,rfl,.stuck rfl (by intro t h; cases h; simp [withoutRule] at *)⟩
    obtain ⟨m,r,h⟩ := ih ok.2 ((List.mem_cons.mp hit).resolve_left eq)
    exact ⟨m,r,.next (.evidence (by simp [withoutRule, Ne.symm eq]) ok.1) h⟩

end Work
namespace Build

def Yields (action : Build α) (out : α) : Prop :=
  (action.run allRules Work.done).result = .accept out

def stage (action : Build α) (next : α → Build β) : Build β :=
  ⟨fun enabled k => (action.run enabled Work.done).thenDo (fun a => (next a).run enabled k)⟩

theorem stage_accept (accepted : Yields (stage action next) out) :
    ∃ a, Yields action a ∧ Yields (next a) out :=
  Work.thenDo_accept _ _ allRules accepted

/-- An accepted result together with every logical premise in its trace. -/
def Checked (action : Build α) (out : α) : Prop :=
  Yields action out ∧ Work.Ready (action.run allRules Work.done)

theorem stage_checked (accepted : Checked (stage action next) out) :
    ∃ a, Checked action a ∧ Checked (next a) out := by
  obtain ⟨a,left,right⟩ := stage_accept accepted.1
  have ready := Work.thenDo_ready _ _ allRules left accepted.2
  exact ⟨a,⟨left,ready.1⟩,⟨right,ready.2⟩⟩

end Build

end Reference.Shared
