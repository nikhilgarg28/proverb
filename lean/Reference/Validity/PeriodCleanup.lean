import Reference.Validity.PeriodPayments
import Reference.Validity.PeriodLaws

/-! At the end of a resolved body, first set aside the local fallbacks. The ordinary drop service gets exactly that reservation and the reverse declaration order of the remaining drop sites. Examine the block slots in the resulting state. The exit code consumes the selected permissions by key. -/
namespace Reference.Validity.PeriodCleanup
open PeriodSlots AliasKeys PeriodSchedule PeriodTake PeriodPayments

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
structure Request where
  saved : List (Owner × Nat)
  drops : List Nat

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
structure Block where
  head : List Component
  locals : List Nat
  initial : Before
  drop : Stage Request After Unit

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
structure Exit where
  saved : List (Owner × Nat)
  payments : List Payment
  trace : List Event

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
def request (b : Block) : Request :=
  ⟨reserve b.initial (groups b.head),b.locals.reverse⟩

variable (policy : Policy)

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
def close (b : Block) : Except Unit Exit := do
  let req := request b
  let post ← b.drop.check req
  let ps ← settle b.initial post (groups b.head)
  return ⟨req.saved,ps,req.drops.map .drop ++ (plan policy b.head).after⟩

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
def Valid (b : Block) (x : Exit) :=
  x.saved = reserve b.initial (groups b.head) ∧
  (∃ post, b.drop.valid ⟨x.saved,b.locals.reverse⟩ post ∧
    Each (Pays b.initial post) (groups b.head) x.payments) ∧
  ∃ o, PeriodSchedule.Valid policy b.head o ∧
    x.trace = (b.locals.map Event.drop).reverse ++ o.after

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
theorem closed (b : Block) (x : Exit) : close policy b = .ok x ↔ Valid policy b x := by
  simp only [close,bind_ok,Stage.accepts,settled,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,ok,_,p,rfl⟩
    exact ⟨rfl,⟨_,ok,p⟩,_,(planned ..).mp rfl,by simp [request]⟩
  · rcases x with ⟨src,ps,t⟩
    rintro ⟨eq,⟨post,ok,p⟩,o,h,order⟩
    dsimp only at eq ok p order
    rw [← (planned ..).mpr h] at order
    subst src t
    exact ⟨post,ok,ps,p,by simp [request]⟩

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
def stage := Stage.ofDecision (close policy) (Valid policy) (closed policy)

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
theorem possible (b : Block) :
    (∃ x, (stage policy).valid b x) ↔ ∃ post, b.drop.valid (request b) post ∧
      ∀ k ∈ groups b.head, ¬(early (b.initial k) = none ∧ post k = none) := by
  constructor
  · rintro ⟨x,h⟩
    change Valid policy b x at h
    obtain ⟨eq,⟨post,a,p⟩,_⟩ := h
    rw [eq] at a
    exact ⟨post,a,(complete _).mp ⟨_,p⟩⟩
  · rintro ⟨post,ok,all⟩
    obtain ⟨ps,p⟩ := (complete _).mpr all
    exact ⟨⟨_,ps,_⟩,show Valid _ _ _ from
      ⟨rfl,⟨post,ok,p⟩,_,(planned ..).mp rfl,rfl⟩⟩

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
theorem fails (b : Block) (ok : b.drop.valid (request b) post)
    (m : k ∈ groups b.head) (a : early (b.initial k) = none) (z : post k = none) :
    (stage policy).check b = .error () := by
  rw [Stage.errors]
  intro yes
  obtain ⟨_,e,h⟩ := (possible policy b).mp yes
  cases b.drop.unique ok e
  exact h k m ⟨a,z⟩

-- spec: ops.using.order ops.using.period.one ops.using.deed elab.hold values.drop.order
theorem paid_once (h : Valid policy b x) :
    (x.payments.map Prod.fst).Nodup ∧
    ∀ s ∈ slots 0 b.head, ∃ src, (key s,src) ∈ x.payments := by
  obtain ⟨_,⟨_,_,p⟩,_⟩ := h
  have paid := PeriodPayments.one _ p
  exact ⟨paid.1,fun _ m => (paid.2 _).mp (held m)⟩

end Reference.Validity.PeriodCleanup
