import Reference.Validity.Stage

/-! Const-argument formation after name resolution and ordinary expression
typing. The expression records the written forms and dependencies needed
here. Its leaves need not be evaluated. Initializers of referenced constants
are separate declarations. For signatures the tree precedes cfg selection. -/
namespace Reference.Validity.ConstForm

-- spec: types.arg.const
inductive Ty where
  | usize
  | other (identity : Nat)
  deriving DecidableEq

-- spec: types.arg.const
inductive Site where
  | generic (expected : Ty) (braced : Bool)
  | length
  | count

-- spec: types.arg.const
def expected : Site → Ty
  | .generic t _ => t
  | .length | .count => .usize

/-- A written path includes its own generic arguments. A generic reference
in a type argument counts as a dependency even in the absence of a direct
const-parameter operand. Other compound forms use a binary tree of parts,
including every branch, operation, type operand and proof. -/
-- spec: types.arg.const
inductive Expr where
  | literal
  | negativeNumber
  | parameter (binder : Nat)
  | name (declaration : Nat)
  | path (declaration : Nat) (arguments : Expr)
  | typeParameter (binder : Nat)
  | cfg
  | compound (left right : Expr)
  deriving DecidableEq

-- spec: types.arg.const
inductive Mark where
  | generic | configuration
  deriving DecidableEq

-- spec: types.arg.const
inductive Contains : Mark → Expr → Prop where
  | parameter : Contains .generic (.parameter i)
  | typeParameter : Contains .generic (.typeParameter i)
  | cfg : Contains .configuration .cfg
  | inPath : Contains k args → Contains k (.path d args)
  | left : Contains k a → Contains k (.compound a b)
  | right : Contains k b → Contains k (.compound a b)

-- spec: types.arg.const
def has (m : Mark) : Expr → Bool
  | .literal | .negativeNumber | .name _ => false
  | .parameter _ | .typeParameter _ => decide (m = .generic)
  | .cfg => decide (m = .configuration)
  | .path _ args => has m args
  | .compound a b => has m a || has m b

-- spec: types.arg.const
theorem contains_iff (m : Mark) (e : Expr) : has m e = true ↔ Contains m e := by
  constructor
  · induction e with
    | literal | negativeNumber | name => simp [has]
    | parameter => simp only [has, decide_eq_true_eq]; rintro rfl; exact .parameter
    | typeParameter => simp only [has, decide_eq_true_eq]; rintro rfl; exact .typeParameter
    | cfg => simp only [has, decide_eq_true_eq]; rintro rfl; exact .cfg
    | path _ _ ih => exact fun h => .inPath (ih h)
    | compound _ _ l r =>
      rw [has, Bool.or_eq_true]
      exact fun h => h.elim (fun a => .left (l a)) (fun b => .right (r b))
  · intro h
    induction h <;> simp_all [has]

/-- The type and the scope of any parameters inside a resolved constant
path were checked when resolving the path. The free parameter case needs
the actual declaration identity of a const parameter in this scope. -/
-- spec: types.arg.const
inductive Eligible (scope : List Nat) : Expr → Prop where
  | param : n ∈ scope → Eligible scope (.parameter n)
  | named : Eligible scope (.path d args)
  | closed : ¬ Contains .generic e → Eligible scope e

-- spec: types.arg.const
def eligible (scope : List Nat) : Expr → Bool
  | .parameter n => decide (n ∈ scope)
  | .path _ _ => true
  | e => !has .generic e

-- spec: types.arg.const
theorem eligible_iff (scope : List Nat) (e : Expr) :
    eligible scope e = true ↔ Eligible scope e := by
  constructor
  · cases e with
    | parameter n => simp only [eligible, decide_eq_true_eq]; exact Eligible.param
    | path => exact fun _ => .named
    | _ =>
      intro h
      apply Eligible.closed
      rw [← contains_iff]
      simpa only [eligible, Bool.not_eq_true', Bool.not_eq_true] using h
  · intro h
    cases h with
    | param m => simp [eligible,m]
    | named => rfl
    | closed h =>
      rw [← contains_iff] at h
      cases e <;> simp_all [eligible, has]

-- spec: types.arg.const
inductive Spelling : Site → Expr → Prop where
  | length : Spelling .length e
  | count : Spelling .count e
  | braced : Spelling (.generic t true) e
  | literal : Spelling (.generic t false) .literal
  | negative : Spelling (.generic t false) .negativeNumber
  | param : Spelling (.generic t false) (.parameter n)
  | simple : Spelling (.generic t false) (.name d)
  | named : Spelling (.generic t false) (.path d args)

-- spec: types.arg.const
def spelling : Site → Expr → Bool
  | .generic _ false, e => match e with
    | .literal | .negativeNumber | .parameter _ | .name _ | .path _ _ => true
    | _ => false
  | _, _ => true

-- spec: types.arg.const
theorem spelling_iff (s : Site) (e : Expr) : spelling s e = true ↔ Spelling s e := by
  constructor
  · cases s with
    | length => exact fun _ => .length
    | count => exact fun _ => .count
    | generic t b =>
      cases b with
      | true => exact fun _ => .braced
      | false => cases e <;> intro h <;> first | constructor | contradiction
  · intro h; cases h <;> rfl

-- spec: types.arg.const
structure Input where
  site : Site
  signature : Bool
  scope : List Nat
  actual : Ty
  expr : Expr

-- spec: types.arg.const
def Valid (i : Input) (e : Expr) : Prop :=
  i.actual = expected i.site ∧ Spelling i.site e ∧ Eligible i.scope e ∧
  (i.signature = true → ¬ Contains .configuration e) ∧ e = i.expr

-- spec: types.arg.const
def check (i : Input) : Except Unit Expr :=
  if i.actual = expected i.site ∧ spelling i.site i.expr = true ∧ eligible i.scope i.expr = true ∧
      (i.signature = true → has .configuration i.expr ≠ true)
  then .ok i.expr else .error ()

-- spec: types.arg.const
theorem formation (i : Input) (e : Expr) : check i = .ok e ↔ Valid i e := by
  by_cases same : e = i.expr
  · subst e
    simp [check, Valid, contains_iff, spelling_iff, eligible_iff]
  · simp [check, Valid, same]
    split <;> simp [Ne.symm same]

-- spec: types.arg.const
def stage : Stage Input Expr Unit := Stage.ofDecision check Valid formation

-- spec: types.arg.const
theorem wrong_type (i : Input) (h : i.actual ≠ expected i.site) :
    check i = .error () := by simp [check,h]

-- spec: types.arg.const
theorem computed (i : Input) (a b : Expr) (form : i.expr = .compound a b)
    (mentions : Contains .generic i.expr) : check i = .error () := by
  have hit := (contains_iff ..).mpr mentions
  simp [check, form, eligible, form ▸ hit]

-- spec: types.arg.const
theorem in_signature (i : Input) (sig : i.signature = true)
    (nested : Contains .configuration i.expr) : check i = .error () := by
  simp [check, sig, (contains_iff ..).mpr nested]

-- spec: types.arg.const types.arg.const.infer types.array
theorem length (sig : Bool) (scope : List Nat) (t : Ty) (e result : Expr) :
    check ⟨.length,sig,scope,t,e⟩ = .ok result ↔
      t = .usize ∧ Eligible scope result ∧
      (sig = true → ¬ Contains .configuration result) ∧ result = e := by
  simp [formation, Valid, expected, Spelling.length]

-- spec: types.arg.const
theorem count (sig : Bool) (scope : List Nat) (t : Ty) (e : Expr) :
    check ⟨.count,sig,scope,t,e⟩ = check ⟨.length,sig,scope,t,e⟩ := rfl

-- spec: types.arg.const
theorem relation (scope : List Nat) (n : Nat) (declared : n ∈ scope) :
    check ⟨.generic .usize false,false,scope,.usize,.parameter n⟩ = .ok (.parameter n) ∧
    check ⟨.length,true,scope,.usize,.compound (.parameter n) .literal⟩ = .error () := by
  exact ⟨by simp [check, expected, spelling, eligible, declared], rfl⟩

/-- A name can refer to a configuration-dependent initializer. Only the
syntax of the path itself is part of the signature. -/
-- spec: types.arg.const
theorem configuration (name : Nat) :
    let direct := Expr.compound .cfg (.compound .literal .literal)
    check ⟨.length,true,[],.usize,.name name⟩ = .ok (.name name) ∧
    check ⟨.length,true,[],.usize,direct⟩ = .error () ∧
    check ⟨.length,false,[],.usize,direct⟩ = .ok direct := by
  exact ⟨rfl,rfl,rfl⟩

-- spec: types.arg.const
theorem arguments (n limit member : Nat) :
    let constant := Expr.name limit
    let associated := Expr.name member
    let product := Expr.compound constant .literal
    check ⟨.generic .usize false,false,[n],.usize,.parameter n⟩ = .ok (.parameter n) ∧
    check ⟨.length,true,[n],.usize,product⟩ = .ok product ∧
    check ⟨.generic .usize true,false,[n],.usize,product⟩ = .ok product ∧
    check ⟨.generic .usize false,false,[n],.usize,product⟩ = .error () ∧
    check ⟨.generic .usize false,true,[n],.usize,.literal⟩ = .ok .literal ∧
    check ⟨.generic .usize false,true,[n],.usize,constant⟩ = .ok constant ∧
    check ⟨.generic .usize false,true,[n],.usize,associated⟩ = .ok associated := by
  exact ⟨by simp [check, expected, spelling, eligible], rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: types.arg.const
theorem associated (n decl : Nat) :
    let path := Expr.path decl (.typeParameter n)
    check ⟨.generic .usize false,false,[],.usize,path⟩ = .ok path ∧
    check ⟨.length,true,[],.usize,path⟩ = .ok path ∧
    check ⟨.length,true,[],.usize,.compound path .literal⟩ = .error () := by
  exact ⟨rfl,rfl,rfl⟩

-- spec: types.arg.const
theorem tag : check ⟨.generic (.other 8) false,true,[],.other 1,.literal⟩ = .error () := rfl

end Reference.Validity.ConstForm
