import Reference.Validity.ClosurePrefix
import Reference.Validity.ClosureMentions
import Reference.Validity.EquationPattern

/-! At a written list of angle names. The selected trait method supplies
its generic signature in declaration order. Kinds and bounds are ordinary
resolved signatures, compared after alpha alignment. The written names
are distinct binder identities from ordinary binder resolution. -/
namespace Reference.Validity.ClosureBinders
open EquationPattern (Expr)

-- spec: fn.closure.generics
structure Formal where
  kind : Expr
  bounds : List Expr

-- spec: fn.closure.generics
structure Written where
  id : Nat
  bounds : Option (List Expr)

-- spec: fn.closure.generics
abbrev Binding := Nat × Formal

-- spec: fn.closure.generics
inductive Aligned : List Formal → List Written → List Binding → Prop where
  | nil : Aligned [] [] []
  | implicitBound : Aligned fs ns bs → Aligned (f :: fs) (⟨i,none⟩ :: ns) ((i,f) :: bs)
  | restated : Aligned fs ns bs → Aligned (f :: fs) (⟨i,some f.bounds⟩ :: ns) ((i,f) :: bs)

-- spec: fn.closure.generics
def align : List Formal → List Written → Except Unit (List Binding)
  | [],[] => .ok []
  | f::fs,n::ns =>
    if n.bounds = none ∨ n.bounds = some f.bounds then
      (align fs ns).map ((n.id,f) :: ·)
    else .error ()
  | _,_ => .error ()

-- spec: fn.closure.generics
theorem aligned (fs : List Formal) (ns : List Written) (bs : List Binding) :
    align fs ns = .ok bs ↔ Aligned fs ns bs := by
  constructor
  · induction fs generalizing ns bs with
    | nil => cases ns <;> intro e <;> cases e; constructor
    | cons f fs ih =>
      cases ns with
      | nil => intro e; cases e
      | cons n ns =>
        rcases n with ⟨i,b⟩
        rw [align]; split
        · rename_i matchBound
          cases h : align fs ns with
          | error => intro e; cases e
          | ok out =>
            intro e; cases e
            change b = none ∨ b = some f.bounds at matchBound
            rcases matchBound with rfl | rfl
            · exact .implicitBound ((ih _ _) h)
            · exact .restated ((ih _ _) h)
        · intro e; cases e
  · intro h; induction h with
    | nil => rfl
    | implicitBound _ ih | restated _ ih => simp [align,ih,Except.map]

-- spec: fn.closure.generics
inductive Target where
  | trait (params : List Formal)
  | closureType
  | unknown

-- spec: fn.closure.generics
inductive Binds : Target → List Written → List Binding → Prop where
  | method : Aligned fs ns bs → Binds (.trait fs) ns bs

-- spec: fn.closure.generics
def bind : Target → List Written → Except Unit (List Binding)
  | .trait fs,ns => align fs ns
  | _,_ => .error ()

-- spec: fn.closure.generics
theorem bound (t : Target) (ns : List Written) (bs : List Binding) :
    bind t ns = .ok bs ↔ Binds t ns bs := by
  constructor
  · cases t with
    | trait fs => exact fun h => .method ((aligned ..).mp h)
    | _ => intro h; cases h
  · intro h; cases h with | method a => exact (aligned ..).mpr a

-- spec: fn.closure.generics
def stage (t : Target) := Stage.ofDecision (bind t) (Binds t) (bound t)

-- spec: fn.closure.generics
theorem order (ok : Aligned fs ns bs) :
    bs.map Prod.fst = ns.map Written.id ∧ bs.map Prod.snd = fs ∧ fs.length = ns.length := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | implicitBound _ ih | restated _ ih => simp [ih.1,ih.2.1,ih.2.2]

-- spec: fn.closure.generics
inductive Site where
  | body | parameterType | needType

-- spec: fn.closure.generics fn.closure.needs.about
def extend (s : ClosureMentions.Scope) (bs : List Binding) (_ : Site) : ClosureMentions.Scope :=
  { s with generics := bs.map Prod.fst ++ s.generics }

-- spec: fn.closure.generics fn.closure.needs.about
theorem available (ok : Aligned fs ns bs) (s : ClosureMentions.Scope) (site : Site) (i : Nat) :
    ClosureMentions.Allowed (extend s bs site) (.generic i) ↔
      i ∈ ns.map Written.id ∨ i ∈ s.generics := by
  have e : (extend s bs site).generics = ns.map Written.id ++ s.generics := by
    simp [extend,(order ok).1]
  constructor
  · intro h; cases h with | generic m => rw [e] at m; exact List.mem_append.mp m
  · intro h; exact .generic (by rw [e]; exact List.mem_append.mpr h)

end Reference.Validity.ClosureBinders
