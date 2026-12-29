import Reference.Validity.ConstParameter

/-! Literal class membership after ordinary type and field resolution.
A declaration sees generic field types. An instance sees the actual types
of all fields of all variants, regardless of which variant a value uses.
Static handles here are already well typed, including the bound on the
referent. A use of a type parameter sees its available class bounds. -/
namespace Reference.Validity.LiteralClass

-- spec: types.class.literal
inductive Kind where
  | structureType | enumeration | unionType

-- spec: types.class.literal
inductive Field where
  | parameter (binder : Nat)
  | resolved (literal : Bool)
  deriving DecidableEq

-- spec: types.class.literal
structure Declaration where
  kind : Kind
  fields : List Field
  noDiscard : Bool := false
  destructor : Bool := false

-- spec: types.class.literal
inductive FieldOk : Field → Prop where
  | param : FieldOk (.parameter i)
  | literal : FieldOk (.resolved true)

-- spec: types.class.literal
def Derivable (d : Declaration) : Prop :=
  d.noDiscard = false ∧ d.destructor = false ∧ ∀ f ∈ d.fields, FieldOk f

-- spec: types.class.literal
def derive (d : Declaration) : Except Unit Kind :=
  if d.noDiscard || d.destructor || d.fields.contains (.resolved false) then .error ()
  else .ok d.kind

-- spec: types.class.literal
theorem derives (d : Declaration) (k : Kind) :
    derive d = .ok k ↔ Derivable d ∧ k = d.kind := by
  have fields : (∀ f ∈ d.fields, FieldOk f) ↔ Field.resolved false ∉ d.fields := by
    constructor
    · intro ok bad; cases ok _ bad
    · intro h f m
      cases f with
      | parameter => exact .param
      | resolved b => cases b; exact False.elim (h m); exact .literal
  simp [derive, Derivable, fields]
  split <;> simp_all <;> grind

-- spec: types.class.literal
theorem permitted (d : Declaration) : (derive d).isOk = true ↔ Derivable d := by
  cases h : derive d with
  | ok k => exact iff_of_true rfl ((derives ..).mp h).1
  | error e =>
    refine iff_of_false (by intro h; cases h) (fun ok => ?_)
    have eq := (derives d d.kind).mpr ⟨ok,rfl⟩
    simp [h] at eq

-- spec: types.class.literal
def deriveStage : Stage Declaration Kind Unit :=
  Stage.ofDecision derive (fun d k => Derivable d ∧ k = d.kind) derives

-- spec: types.class.literal
inductive Base where
  | integer | boolean | character | float | unit | str | staticHandle | proof

-- spec: types.class.literal
inductive Exclusion where
  | pointer | permission | logical | functionPointer | closure | owning | other

/-- A derived node carries the declaration with its derive request.
The field arguments are the result of substitution by type formation.
An aggregate without a derive is represented separately. -/
-- spec: types.class.literal
inductive Ty where
  | base (b : Base)
  | tuple (items : List Ty)
  | array (n : Nat) (t : Ty)
  | slice (t : Ty)
  | derived (d : Declaration) (fields : List Ty)
  | undeclared (k : Kind)
  | variableRef (i : Nat)
  | excluded (why : Exclusion)

variable (bounds : List Nat)

-- spec: types.class.literal
inductive Has : Ty → Prop where
  | base : Has (.base b)
  | tuple : (∀ t ∈ ts, Has t) → Has (.tuple ts)
  | array : Has t → Has (.array n t)
  | slice : Has t → Has (.slice t)
  | derived : Derivable d → ts.length = d.fields.length →
      (∀ t ∈ ts, Has t) → Has (.derived d ts)
  | bound : i ∈ bounds → Has (.variableRef i)

-- spec: types.class.literal
def member : Ty → Bool
  | .base _ => true
  | .tuple ts => ts.all member
  | .derived d ts => (derive d).isOk && decide (ts.length = d.fields.length) && ts.all member
  | .array _ t | .slice t => member t
  | .variableRef i => bounds.contains i
  | .undeclared _ | .excluded _ => false

-- spec: types.class.literal
theorem membership (t : Ty) : member bounds t = true ↔ Has bounds t := by
  constructor
  · induction t using member.induct with
    | case1 => exact fun _ => .base
    | case2 ts ih =>
      simp only [member, List.all_eq_true]
      exact fun all => .tuple (fun t m => ih t m (all t m))
    | case3 d ts ih =>
      simp only [member, Bool.and_eq_true, permitted, decide_eq_true_eq, List.all_eq_true]
      rintro ⟨⟨ok,len⟩,all⟩
      exact .derived ok len (fun t m => ih t m (all t m))
    | case4 _ _ ih => exact fun h => .array (ih (by simpa only [member] using h))
    | case5 _ ih => exact fun h => .slice (ih (by simpa only [member] using h))
    | case6 => simp only [member, List.contains_iff_mem]; exact Has.bound
    | _ => simp [member]
  · intro h
    induction h <;> simp_all [member, permitted]

-- spec: types.class.literal
def check (t : Ty) : Except Unit Ty := if member bounds t then .ok t else .error ()

-- spec: types.class.literal
theorem accepts (t out : Ty) :
    check bounds t = .ok out ↔ Has bounds t ∧ out = t := by
  cases h : member bounds t <;> simp [check, ← membership, h, eq_comm]

-- spec: types.class.literal
def stage : Stage Ty Ty Unit :=
  Stage.ofDecision (check bounds) (fun t out => Has bounds t ∧ out = t) (accepts bounds)

-- spec: types.class.literal
theorem instance_iff (d : Declaration) (ts : List Ty) :
    member bounds (.derived d ts) = true ↔
      Derivable d ∧ ts.length = d.fields.length ∧ ∀ t ∈ ts, Has bounds t := by
  simp [member, List.all_eq_true, membership, permitted, and_assoc]

-- spec: types.class.literal
theorem composite (n : Nat) (t : Ty) :
    member bounds (.array n t) = member bounds t ∧
    member bounds (.slice t) = member bounds t ∧
    (member bounds (.variableRef n) = true ↔ n ∈ bounds) := by
  simp [member]

-- spec: types.class.literal
theorem exclusions (k : Kind) (why : Exclusion) :
    check bounds (.undeclared k) = .error () ∧ check bounds (.excluded why) = .error () := by
  simp [check, member]

-- spec: types.class.literal const.proof
theorem proof_field (k : Kind) :
    derive ⟨k,[.resolved true],false,false⟩ = .ok k ∧
    check bounds (.base .proof) = .ok (.base .proof) := by
  exact ⟨rfl, by simp [check, member]⟩

-- spec: types.class.literal
theorem maybe :
    let d : Declaration := ⟨.enumeration,[.parameter 0],false,false⟩
    derive d = .ok .enumeration ∧
    member [] (.derived d [.base .integer]) = true ∧
    member [] (.derived d [.excluded .pointer]) = false := by
  intro d
  have ok : derive d = .ok .enumeration := rfl
  exact ⟨ok, by simp [member, ok]; exact ⟨rfl,rfl⟩, by simp [member]⟩

-- spec: types.class.literal
theorem version :
    let d : Declaration := ⟨.structureType,[.resolved true,.resolved true,.resolved true],false,false⟩
    derive d = .ok .structureType ∧
    member [] (.derived d [.base .integer,.base .integer,.base .staticHandle]) = true := by
  intro d
  have ok : derive d = .ok .structureType := rfl
  exact ⟨ok, by simp [member, ok]; exact ⟨rfl,rfl⟩⟩

-- spec: types.class.literal
theorem invalid (k : Kind) :
    derive ⟨k,[.resolved false,.resolved true],false,false⟩ = .error () ∧
    derive ⟨k,[.resolved true],false,true⟩ = .error () ∧
    derive ⟨k,[],true,false⟩ = .error () :=
  ⟨rfl,rfl,rfl⟩

/-- Structural evidence, proof paths and generic dependencies come from
the other declaration checks. Only this class supplies Literal evidence. -/
-- spec: types.class.literal types.param.const
def profile (ty : ConstForm.Ty) (t : Ty) (structural : Bool)
    (paths : List (List Nat)) (uses : List Nat) : ConstParameter.Profile :=
  ⟨ty, (if member bounds t then [.literal] else []) ++
       (if structural then [.structural] else []), paths, uses⟩

-- spec: types.class.literal types.param.const
theorem parameter (owner : ConstParameter.Owner) (ty : ConstForm.Ty) (t : Ty)
    (structural : Bool) (paths : List (List Nat)) (uses : List Nat) (out : ConstForm.Ty) :
    ConstParameter.admit owner (profile bounds ty t structural paths uses) = .ok out ↔
      Has bounds t ∧ structural = true ∧ paths = [] ∧ uses = [] ∧ out = ty := by
  rw [ConstParameter.admitted]
  cases h : member bounds t <;> cases structural <;>
    simp [profile, ConstParameter.EligibleType, ← membership, h, ← List.eq_nil_iff_forall_not_mem,
      and_assoc]

end Reference.Validity.LiteralClass
