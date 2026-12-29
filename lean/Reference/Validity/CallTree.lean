import Reference.Validity.StructuralCalls

/-! Semantic termination argument. Trees describe derivations, not
observable data obtained by eliminating a proof. A branch key can
include an entire application of a universally quantified premise.
There is no finite branching or natural height assumption. -/
namespace Reference.Validity.CallTree
open Smaller StructuralCalls

-- spec: logic.fn.total.nested logic.fn.total.prop
inductive Tree (B : Type) where
  | node (has : B → Prop) (child : ∀ b, has b → Tree B)

variable {B X : Type} {n : Nat}

-- spec: logic.fn.total.nested logic.fn.total.prop
inductive Child : Tree B → Tree B → Prop where
  | select {has : B → Prop} {child : ∀ b, has b → Tree B} (b : B) (h : has b) :
      Child (child b h) (.node has child)

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem founded (B : Type) : WellFounded (@Child B) := by
  constructor
  intro t
  induction t with
  | node has child ih =>
    constructor
    intro y step
    cases step with
    | select b h => exact ih b h

/-- A resolved field or pattern projection follows one branch when it
is direct. A projection outside the structural fragment has no required
relation to the parent. -/
-- spec: logic.fn.total.nested logic.fn.total.prop
inductive Trace (ret : Bool) (param : Parameter) : List Step → Tree B → Tree B → Prop where
  | here : Trace ret param [] root root
  | next : (Direct ret param s → Child mid root) → Trace ret param ss mid leaf →
      Trace ret param (s :: ss) root leaf

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem below {ret : Bool} {param : Parameter} {path : List Step} {x y : Tree B}
    (pathTaken : Trace ret param path x y) (nonempty : path ≠ [])
    (all : ∀ s ∈ path, Direct ret param s) : Relation.TransGen Child y x := by
  induction pathTaken with
  | here => contradiction
  | @next s mid root ss leaf edge steps ih =>
    have one := edge (all s (.head _))
    cases ss with
    | nil => cases steps; exact .single one
    | cons a tail =>
      exact .tail (ih (by simp) (fun t mem => all t (.tail _ mem))) one

/-- X is a complete invocation, including all original arguments.
The relation describes evaluation of a particular resolved call site
at the actual next invocation. -/
-- spec: logic.fn.total logic.fn.total.nested logic.fn.total.prop
abbrev Invokes (X : Type) := Nat → X → X → Prop

-- spec: logic.fn.total logic.fn.total.nested logic.fn.total.prop
def Next (cs : List (Call n)) (run : Invokes X) (y x : X) :=
  ∃ c ∈ cs, run c.site x y

-- spec: logic.fn.total.nested logic.fn.total.prop
def Projects (h : Header n) (cs : List (Call n)) (run : Invokes X)
    (tree : X → Fin n → Tree B) :=
  ∀ c ∈ cs, ∀ x y, run c.site x y → ∀ i j path, c.argument i = .matched j path →
    Trace h.returnsProof (h.parameters j) path (tree x j) (tree y i)

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem descends (h : Header n) (cs : List (Call n)) (run : Invokes X)
    (tree : X → Fin n → Tree B) (model : Projects h cs run tree)
    (i : Fin n) (fixedSlot : Common h cs i) :
    Subrelation (Next cs run) (InvImage (Relation.TransGen Child) (fun x => tree x i)) := by
  rintro y x ⟨c,member,step⟩
  obtain ⟨j,path,eq,rfl,ne,good⟩ := fixedSlot c member
  exact below (model c member x y step _ _ _ eq) ne good

-- spec: logic.fn.total logic.fn.total.nested logic.fn.total.prop
theorem terminating (h : Header n) (cs : List (Call n)) (run : Invokes X)
    (tree : X → Fin n → Tree B) (model : Projects h cs run tree)
    (out : List (Fin n)) (ok : structural h cs = .ok out) : WellFounded (Next cs run) := by
  cases cs with
  | nil =>
    exact ⟨fun _ => .intro _ fun _ step => by
      obtain ⟨c,mem,_⟩ := step
      contradiction⟩
  | cons c cs =>
    obtain ⟨i,_,usable⟩ := fixed _ _ _ ok (by simp)
    exact Subrelation.wf (descends h _ run tree model i usable)
      (InvImage.wf (fun x => tree x i) (founded B).transGen)

/-- Equations hold for the complete invocation. Any two solutions
agree even when termination was justified using different parameters. -/
-- spec: logic.fn.total logic.fn.total.nested logic.fn.total.prop
def Solves (R : X → X → Prop) {Y : X → Sort u}
    (body : (x : X) → ((y : X) → R y x → Y y) → Y x) (f : ∀ x, Y x) :=
  ∀ x, f x = body x (fun y _ => f y)

-- spec: logic.fn.total logic.fn.total.nested logic.fn.total.prop
theorem equation (R : X → X → Prop) (wf : WellFounded R) {Y : X → Sort u}
    (body : (x : X) → ((y : X) → R y x → Y y) → Y x) :
    Solves R body (wf.fix body) := WellFounded.fix_eq wf body

-- spec: logic.fn.total logic.fn.total.nested logic.fn.total.prop
theorem unique (R : X → X → Prop) (wf : WellFounded R) {Y : X → Sort u}
    (body : (x : X) → ((y : X) → R y x → Y y) → Y x) (f g : ∀ x, Y x)
    (a : Solves R body f) (b : Solves R body g) : f = g := by
  funext x
  induction x using wf.induction with
  | h x ih =>
    rw [a x,b x]
    exact congrArg (body x) (funext fun y => funext fun edge => ih y edge)

end Reference.Validity.CallTree
