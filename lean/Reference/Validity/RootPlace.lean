import Reference.Validity.RootGrant

/-! A live root at a resolved, accessible path. Each step tracks one occurrence through ordinary movement, including a move into a field or out of the function. The destination has already passed ordinary type and ownership checks. The old position cannot be used to move the same occurrence again. -/
namespace Reference.Validity.RootPlace
open RootKind

-- spec: perm.root
inductive Location where
  | localPlace (id : Nat)
  | member (parent : Location) (field : Nat)
  | returned (index : Nat)
  deriving DecidableEq

-- spec: perm.root
inductive Action where
  | move (to : Location)
  | lend
  | discard
  | copy
  | literal

-- spec: perm.root
abbrev Place := Option (Kind × Location)

-- spec: perm.root
structure Request where
  state : Place
  source : Location
  action : Action

-- spec: perm.root
structure Out where
  next : Place
  loan : Option Kind

-- spec: perm.root
inductive Valid : Request → Out → Prop where
  | move : Valid ⟨some (k,p),p,.move q⟩ ⟨some (k,q),none⟩
  | lend : Valid ⟨some (k,p),p,.lend⟩ ⟨some (k,p),some k⟩
  | discard : Valid ⟨some (k,p),p,.discard⟩ ⟨none,none⟩

-- spec: perm.root
def check (r : Request) : Except Unit Out :=
  match r.state with
  | none => .error ()
  | some (k,p) =>
    if r.source = p then
      match r.action with
      | .move q => .ok ⟨some (k,q),none⟩
      | .lend => .ok ⟨r.state,some k⟩
      | .discard => .ok ⟨none,none⟩
      | _ => .error ()
    else .error ()

-- spec: perm.root
theorem checked (r : Request) (o : Out) : check r = .ok o ↔ Valid r o := by
  constructor
  · obtain ⟨_|⟨k,p⟩,x,m⟩ := r
    · intro h; cases h
    · simp only [check]
      by_cases eq : x = p
      · subst x
        simp only [↓reduceIte]
        cases m <;> intro h <;> cases h <;> constructor
      · simp [eq]
  · intro h
    cases h <;> simp [check]

-- spec: perm.root
def stage := Stage.ofDecision check Valid checked

-- spec: perm.root
def Held (k : Kind) (s : Place) := ∃ p, s = some (k,p)

-- spec: perm.root
def Step (s t : Place) := ∃ x a k, Valid ⟨s,x,a⟩ ⟨t,k⟩

-- spec: perm.root
theorem from_source (h : Step s t) (out : Held k t) : Held k s := by
  obtain ⟨x,a,loan,ok⟩ := h
  obtain ⟨p,eq⟩ := out
  cases ok <;> cases eq <;> exact ⟨_,rfl⟩

-- spec: perm.root
theorem returns (h : Steps Step s (some (k,.returned i))) : Held k s := by
  suffices ∀ t, Steps Step s t → Held k t → Held k s from this _ h ⟨_,rfl⟩
  clear h
  intro t steps
  induction steps with
  | refl => exact id
  | next step _ ih => exact fun out => from_source step (ih out)

-- spec: perm.root
theorem stored (k : Kind) (p : Location) (i : Nat) :
    let q := Location.member p i
    stage.check ⟨some (k,p),p,.move q⟩ = .ok ⟨some (k,q),none⟩ ∧
    stage.check ⟨some (k,q),p,.lend⟩ = .error () ∧
    stage.check ⟨some (k,q),q,.lend⟩ = .ok ⟨some (k,q),some k⟩ := by
  intro q
  refine ⟨(Stage.accepts ..).mpr .move,?_,(Stage.accepts ..).mpr .lend⟩
  have ne : p ≠ q := by
    intro eq
    have smaller : sizeOf p < sizeOf q := by dsimp [q]; simp; omega
    exact (Nat.ne_of_lt smaller) (congrArg sizeOf eq)
  change (check ⟨some (k,q),p,.lend⟩).mapError (fun _ => ()) = .error ()
  simp [check,ne,Except.mapError]

-- spec: perm.root perm.root.duplicate
theorem affine (k : Kind) (p : Location) :
    stage.check ⟨some (k,p),p,.discard⟩ = .ok ⟨none,none⟩ ∧
    stage.check ⟨some (k,p),p,.copy⟩ = .error () := by
  refine ⟨(Stage.accepts ..).mpr .discard,?_⟩
  rw [Stage.errors]; rintro ⟨_,h⟩; cases h

end Reference.Validity.RootPlace
