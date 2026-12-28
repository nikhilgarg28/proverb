import Reference.Validity.PeriodSlots
import Reference.Validity.PeriodOnly

/-! Enter left to right and exit right to left. The two period permutations are parameters while the order between different Period types is open. The order laws do not need a choice. A component uses the same owner for its entry evidence and its exit evidence. -/
namespace Reference.Validity.PeriodSchedule
open AliasKeys PeriodSlots

-- spec: ops.using.period.one ops.using.order elab.hold
structure Order where
  arrange : List Nat → List Nat
  permutes : ∀ xs, (arrange xs).Perm xs

-- spec: ops.using.period.one ops.using.order elab.hold
def forward : Order := ⟨id,fun _ => .refl _⟩

-- spec: ops.using.period.one ops.using.order elab.hold
def backward : Order := ⟨List.reverse,List.reverse_perm⟩

-- spec: ops.using.period.one ops.using.order elab.hold
structure Policy where
  beginOrder : Order
  endOrder : Order

-- spec: ops.using.period.one ops.using.order elab.hold
inductive Event where
  | hold (s : Slot)
  | start (p : Nat)
  | enter (s : Slot) (k : Owner)
  | stop (p : Nat)
  | leave (s : Slot) (k : Owner)
  | release (s : Slot)
  | drop (localId : Nat)
  deriving DecidableEq

-- spec: ops.using.period.one ops.using.order elab.hold
structure Plan where
  before : List Event
  permissions : List Owner
  after : List Event

-- spec: ops.using.period.one ops.using.order elab.hold
def enter (s : Slot) := Event.enter s (key s)
-- spec: ops.using.period.one ops.using.order elab.hold
def leave (s : Slot) := Event.leave s (key s)

variable (policy : Policy)

-- spec: ops.using.period.one ops.using.order elab.hold
def plan (xs : List Component) : Plan :=
  let ss := slots 0 xs
  let ps := periods xs
  ⟨ss.map .hold ++ (policy.beginOrder.arrange ps).map .start ++ ss.map enter,
    groups xs,
    (policy.endOrder.arrange ps).map .stop ++ (ss.map leave).reverse ++
      (ss.map .release).reverse⟩

-- spec: ops.using.period.one ops.using.order elab.hold
inductive Ordered : List Slot → List Event → List Event → List Event → List Event → Prop where
  | nil : Ordered [] [] [] [] []
  | cons : Ordered ss holds ins outs releases →
      Ordered (s :: ss) (.hold s :: holds) (.enter s (key s) :: ins)
        (outs ++ [.leave s (key s)]) (releases ++ [.release s])

-- spec: ops.using.period.one ops.using.order elab.hold
theorem ordered (ss : List Slot) :
    Ordered ss (ss.map .hold) (ss.map enter) (ss.map leave).reverse (ss.map .release).reverse := by
  induction ss with
  | nil => exact .nil
  | cons s ss ih => simp only [List.map_cons,List.reverse_cons]; exact .cons ih

-- spec: ops.using.period.one ops.using.order elab.hold
theorem canonical (h : Ordered ss hs ins outs rs) :
    hs = ss.map .hold ∧ ins = ss.map enter ∧ outs = (ss.map leave).reverse ∧
    rs = (ss.map .release).reverse := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons _ ih =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ih
    simp [enter,leave,List.reverse_cons]

-- spec: ops.using.period.one ops.using.order elab.hold
def Valid (xs : List Component) (o : Plan) :=
  Keeps [] (assign 0 xs) o.permissions ∧
  ∃ hs ins outs rs, Ordered (slots 0 xs) hs ins outs rs ∧
    o.before = hs ++ (policy.beginOrder.arrange (o.permissions.filterMap period)).map .start ++ ins ∧
    o.after = (policy.endOrder.arrange (o.permissions.filterMap period)).map .stop ++ outs ++ rs

-- spec: ops.using.period.one ops.using.order elab.hold
theorem planned (xs : List Component) (o : Plan) : plan policy xs = o ↔ Valid policy xs o := by
  constructor
  · rintro rfl
    exact ⟨(collected ..).mp rfl,_,_,_,_,ordered _,rfl,rfl⟩
  · rcases o with ⟨before,keys,after⟩
    rintro ⟨keep,_,_,_,_,ord,a,b⟩
    have eq : groups xs = keys := (collected ..).mpr keep
    obtain ⟨rfl,rfl,rfl,rfl⟩ := canonical ord
    dsimp only at a b
    subst keys before after; rfl

-- spec: ops.using.period.one ops.using.order elab.hold
def stage : Stage (List Component) Plan Unit where
  check xs := .ok (plan policy xs)
  valid := Valid policy
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,planned]
  errors _ _ := by simp

-- spec: ops.using.period.one ops.using.order elab.hold
theorem unique_periods (xs : List Component) (ord : Order) :
    (ord.arrange (periods xs)).Nodup ∧
    ∀ p, p ∈ ord.arrange (periods xs) ↔ Owner.period p ∈ (plan policy xs).permissions :=
  ⟨(ord.permutes _).nodup_iff.mpr (one xs).1,fun _ =>
    (ord.permutes _).mem_iff.trans (select ..)⟩

end Reference.Validity.PeriodSchedule
