import Reference.Validity.VersionRead
import Reference.Validity.Traversal

/-! Name lookup in parameter and dependent result types. The tree
keeps rigid syntax and all free occurrences at a binding boundary.
Inner binders have their own boundary. Outer lookup is supplied by
ordinary resolution. Slot numbers start at zero in this signature. -/
namespace Reference.Validity.SignatureRefs
open VersionRead (Tree refs)

-- spec: fn.param.scope fn.closure.result
inductive Root where
  | outer (id : Nat)
  | slot (index : Nat)
  deriving DecidableEq

-- spec: fn.param.scope fn.closure.result
abbrev Scope := Nat → Option Root

-- spec: fn.param.scope
def start (outer : Nat → Option Nat) : Scope := fun n => (outer n).map Root.outer

-- spec: fn.param.scope fn.closure.result
def extend (s : Scope) (name : Option Nat) (i : Nat) : Scope :=
  fun n => if name = some n then some (.slot i) else s n

-- spec: fn.param.scope fn.closure.result
def Earlier (i : Nat) (s : Scope) :=
  ∀ n j, s n = some (.slot j) → j < i

-- spec: fn.param.scope
theorem fresh (outer : Nat → Option Nat) : Earlier 0 (start outer) := by
  intro n j h
  rw [start] at h
  cases e : outer n <;> rw [e] at h <;> cases h

-- spec: fn.param.scope fn.closure.result
theorem extended (h : Earlier i s) (name : Option Nat) : Earlier (i+1) (extend s name i) := by
  intro n j pos
  rw [extend] at pos
  split at pos
  · cases pos; exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h _ _ pos)

-- spec: fn.param.scope fn.closure.result
inductive Resolves (s : Scope) : Tree Nat → Tree Root → Prop where
  | rigid : Resolves s (.rigid k) (.rigid k)
  | ref : s n = some r → Resolves s (.ref n) (.ref r)
  | app : Resolves s a x → Resolves s b y → Resolves s (.app a b) (.app x y)

-- spec: fn.param.scope fn.closure.result
def resolve (s : Scope) : Tree Nat → Except Unit (Tree Root)
  | .rigid k => .ok (.rigid k)
  | .ref n => match s n with
    | some r => .ok (.ref r)
    | none => .error ()
  | .app a b => do
    let x ← resolve s a
    let y ← resolve s b
    return .app x y

-- spec: fn.param.scope fn.closure.result
theorem resolved (s : Scope) (x : Tree Nat) (y : Tree Root) :
    resolve s x = .ok y ↔ Resolves s x y := by
  constructor
  · induction x generalizing y with
    | rigid => intro h; cases h; exact .rigid
    | ref n =>
      rw [resolve]
      cases h : s n <;> intro e <;> cases e
      exact .ref h
    | app a b l r =>
      simp only [resolve,bind_ok,pure,Except.pure,Except.ok.injEq]
      rintro ⟨_,h,_,g,rfl⟩; exact .app (l _ h) (r _ g)
  · intro h
    induction h with
    | rigid => rfl
    | ref h => rw [resolve,h]
    | app _ _ l r => rw [resolve,l,r]; rfl

-- spec: fn.param.scope fn.closure.result
def stage (s : Scope) := Stage.ofDecision (resolve s) (Resolves s) (resolved s)

-- spec: fn.param.scope fn.closure.result
theorem defined (s : Scope) (x : Tree Nat) :
    (∃ y, Resolves s x y) ↔ ∀ n ∈ refs x, ∃ r, s n = some r := by
  induction x with
  | rigid => exact iff_of_true ⟨_,.rigid⟩ (by simp [VersionRead.refs])
  | ref n =>
    simp only [VersionRead.refs,List.forall_mem_singleton]
    constructor
    · rintro ⟨_,a⟩; cases a; exact ⟨_,by assumption⟩
    · rintro ⟨_,a⟩; exact ⟨_,.ref a⟩
  | app _ _ l r =>
    rw [VersionRead.refs,List.forall_mem_append,← l,← r]
    constructor
    · rintro ⟨_,a⟩; cases a with | app p q => exact ⟨⟨_,p⟩,_,q⟩
    · rintro ⟨⟨_,p⟩,_,q⟩; exact ⟨_,.app p q⟩

-- spec: fn.param.scope fn.closure.result
theorem origins (h : Resolves s x y) (r : Root) :
    r ∈ refs y ↔ ∃ n ∈ refs x, s n = some r := by
  induction h with
  | rigid => simp [VersionRead.refs]
  | ref e => simp [VersionRead.refs,e,eq_comm]
  | app _ _ a b =>
    simp only [VersionRead.refs,List.mem_append,a,b,or_and_right,exists_or]

-- spec: fn.param.scope fn.closure.result
theorem past (h : Resolves s x y) (old : Earlier i s) (m : Root.slot j ∈ refs y) : j < i := by
  obtain ⟨_,_,a⟩ := (origins h _).mp m
  exact old _ _ a

end Reference.Validity.SignatureRefs
