import Reference.Validity.PartContent
import Reference.Validity.FieldOpening

/-! A typed path is traversed from its whole parent. At each level
read the child before recursively writing it and rebuilding the parent.
The covering-array exception applies only at the terminal range. -/
namespace Reference.Validity.PartWrite
open BundleIndex PartContent PartCover
open BundleAlias (Length)
open FieldOpening (Level Mentions)

-- spec: core.check.call.part core.check.element
inductive Step where
  | field (level : Level)
  | element (n : Option Length) (i : Term)
  | range (n : Option Length) (a b : Term)

-- spec: core.check.call.part
def project (p : Expr) : Step → Expr
  | .field l => field p l.index
  | .element n i => .index (list n p) i
  | .range n a b => range n p a b

-- spec: core.check.call.part core.check.element
def rebuild (p : Expr) (y : Expr) (last : Bool) : Step → Expr
  | .field l => .put p l.index y
  | .element _ i => .set p i y
  | .range n a b => if last && covers n a b then y else .splice p a b y

-- spec: core.check.call.part core.check.element
inductive Rebuilt (p y : Expr) (last : Bool) : Step → Expr → Prop where
  | field : Rebuilt p y last (.field l) (.put p l.index y)
  | element : Rebuilt p y last (.element n i) (.set p i y)
  | splice : ¬ (last = true ∧ Whole n a b) →
      Rebuilt p y last (.range n a b) (.splice p a b y)
  | covered : last = true → Whole n a b → Rebuilt p y last (.range n a b) y

-- spec: core.check.call.part core.check.element
theorem rebuilt (p y : Expr) (last : Bool) (s : Step) (z : Expr) :
    rebuild p y last s = z ↔ Rebuilt p y last s z := by
  constructor
  · rintro rfl
    cases s with
    | field => exact .field
    | element => exact .element
    | range n a b =>
      rw [rebuild]
      split
      · next h =>
        obtain ⟨l,c⟩ := Bool.and_eq_true .. |>.mp h
        exact .covered l ((covering ..).mp c)
      · next h =>
        exact .splice fun ⟨l,c⟩ => h ((Bool.and_eq_true ..).mpr ⟨l,(covering ..).mpr c⟩)
  · intro h
    cases h with
    | field | element => rfl
    | covered l c => simp [rebuild,l,covering,c]
    | splice no =>
      rw [rebuild]
      split
      · next e => exact False.elim (no (by simpa only [Bool.and_eq_true,covering] using e))
      · rfl

-- spec: core.check.call.part
def free : Step → Bool
  | .field l => !FieldOpening.used l
  | _ => true

-- spec: core.check.call.part
def Unblocked : Step → Prop
  | .field l => ¬ Mentions l
  | _ => True

-- spec: core.check.call.part
theorem unblocked (s : Step) : free s = true ↔ Unblocked s := by
  cases s <;> simp [free,Unblocked,Bool.eq_false_iff,FieldOpening.mentioned]

-- spec: core.check.call.part
inductive Writes (v : Expr) : Expr → List Step → Expr → Prop where
  | terminal : Writes v p [] v
  | through : Unblocked s → Writes v (project p s) path y →
      Rebuilt p y path.isEmpty s z → Writes v p (s :: path) z

-- spec: core.check.call.part
def put (v p : Expr) : List Step → Except Unit Expr
  | [] => .ok v
  | s :: path => do
    if free s then
      let y ← put v (project p s) path
      .ok (rebuild p y path.isEmpty s)
    else .error ()

-- spec: core.check.call.part
theorem written (v p : Expr) (path : List Step) (z : Expr) :
    put v p path = .ok z ↔ Writes v p path z := by
  induction path generalizing p z with
  | nil =>
    constructor
    · intro h; cases h; exact .terminal
    · intro h; cases h; rfl
  | cons s path ih =>
    rw [put,guard_success,unblocked,bind_ok]
    simp only [ih,Except.ok.injEq,rebuilt]
    constructor
    · exact fun ⟨h,_,w,r⟩ => .through h w r
    · intro h
      cases h with
      | through h w r => exact ⟨h,_,w,r⟩

-- spec: core.check.call.part
def stage (v p : Expr) : Stage (List Step) Expr Unit :=
  Stage.ofDecision (put v p) (Writes v p) (written v p)

-- spec: core.check.call.part
theorem allowed (v p : Expr) (path : List Step) :
    (∃ z, put v p path = .ok z) ↔ ∀ s ∈ path, Unblocked s := by
  induction path generalizing p with
  | nil => exact ⟨(fun _ _ h => by cases h),fun _ => ⟨v,rfl⟩⟩
  | cons s path ih =>
    rw [List.forall_mem_cons,← ih (project p s)]
    simp only [put,guard_success,bind_ok,unblocked,Except.ok.injEq]
    exact ⟨fun ⟨_,h,y,ok,_⟩ => ⟨h,y,ok⟩,
      fun ⟨h,y,ok⟩ => ⟨_,h,y,ok,rfl⟩⟩

-- spec: core.check.call.part
theorem blocked (v p : Expr) (pre post : List Step) (l : Level) (h : Mentions l) :
    put v p (pre ++ .field l :: post) = .error () := by
  cases e : put v p (pre ++ .field l :: post) with
  | error err => cases err; rfl
  | ok z =>
    have all := (allowed ..).mp ⟨z,e⟩
    exact False.elim (all (.field l) (by simp) h)

end Reference.Validity.PartWrite
