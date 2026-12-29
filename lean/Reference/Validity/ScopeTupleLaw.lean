import Reference.Validity.ScopeTupleResults

/-! Fungible evidence seen by a client of a conforming standard library.
Share and root identities include their logical arguments. RFC 0080 assigns
implementations to the library. The judgment abstracts from their encoding
in Core. Nominal implementations include checked derives. A parameter can
also name an abstract associated type. The remaining atoms have no evidence. -/
namespace Reference.Validity.ScopeTupleLaw
open PermissionType (Shape)

-- spec: perm.fungible.builtin
inductive Atom where
  | proof (prop : Nat)
  | share (charter asset stake : Nat)
  | root (id : Nat)
  | structureType (id : Nat)
  | enumType (id : Nat)
  | parameter (id : Nat)
  | other (id : Nat)
  deriving DecidableEq

-- spec: perm.fungible.builtin
abbrev Ty := Shape Atom

-- spec: perm.fungible.builtin
structure Env where
  declared : Atom → Bool
  bound : Nat → Bool

variable (env : Env)

-- spec: perm.fungible.builtin
inductive Has : Ty → Prop where
  | proof : Has (.atom (.proof p))
  | share : Has (.atom (.share c a v))
  | root : Has (.atom (.root r))
  | struct : env.declared (.structureType n) = true → Has (.atom (.structureType n))
  | sum : env.declared (.enumType n) = true → Has (.atom (.enumType n))
  | parameter : env.bound n = true → Has (.atom (.parameter n))
  | tuple : (∀ t ∈ ts, Has t) → Has (.tuple ts)
  | merged : Has a → Has b → Has (.merged a b)

-- spec: perm.fungible.builtin
def known : Atom → Bool
  | .proof _ | .share .. | .root _ => true
  | .structureType n => env.declared (.structureType n)
  | .enumType n => env.declared (.enumType n)
  | .parameter n => env.bound n
  | .other _ => false

-- spec: perm.fungible.builtin
def inferLaw : Ty → Bool
  | .atom a => known env a
  | .tuple ts => (ts.map inferLaw).all id
  | .merged a b => inferLaw a && inferLaw b

-- spec: perm.fungible.builtin
theorem inferred (t : Ty) : inferLaw env t = true ↔ Has env t := by
  induction t using Shape.rec (motive_2 := fun ts =>
      (ts.map (inferLaw env)).all id = true ↔ ∀ t ∈ ts, Has env t) with
  | nil => simp
  | cons _ _ ih tail =>
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true,id_eq,ih,tail,List.forall_mem_cons]
  | tuple ts ih =>
    rw [inferLaw,ih]
    exact ⟨.tuple,fun h => by cases h; assumption⟩
  | merged _ _ a b =>
    rw [inferLaw,Bool.and_eq_true,a,b]
    exact ⟨fun h => .merged h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
  | atom a =>
    rw [inferLaw]
    constructor
    · intro h
      cases a <;> simp only [known] at h
      all_goals first | solve | cases h | solve | constructor | solve | constructor; exact h
    · intro h; cases h <;> first | rfl | assumption

-- spec: perm.fungible.builtin
def check (t : Ty) : Except Unit Ty := if inferLaw env t then .ok t else .error ()

-- spec: perm.fungible.builtin
theorem checked (t out : Ty) : check env t = .ok out ↔ Has env t ∧ t = out := by
  rw [check,guard_success,inferred,Except.ok.injEq]

-- spec: perm.fungible.builtin
def stage := Stage.ofDecision (check env) (fun t out => Has env t ∧ t = out) (checked env)

-- spec: perm.fungible.builtin
inductive Nominal : Ty → Prop where
  | struct : Nominal (.atom (.structureType n))
  | sum : Nominal (.atom (.enumType n))

-- spec: perm.fungible.builtin
def needsDeclaration : Ty → Bool
  | .atom (.structureType _) | .atom (.enumType _) => true
  | _ => false

-- spec: perm.fungible.builtin
theorem nominal (t : Ty) : needsDeclaration t = true ↔ Nominal t := by
  constructor
  · unfold needsDeclaration; split <;> intro h <;> first | constructor | cases h
  · intro h; cases h <;> rfl

-- spec: perm.fungible.builtin
theorem only_declared (a : Atom) (h : Nominal (.atom a)) :
    Has env (.atom a) ↔ env.declared a = true := by
  rw [← inferred,inferLaw]; cases h <;> rfl

-- spec: perm.fungible.builtin
theorem supplied (c a v p r : Nat) :
    ∀ t ∈ [Shape.atom (.proof p),Shape.atom (.share c a v),Shape.atom (.root r)],
      (stage env).check t = .ok t ∧ needsDeclaration t = false := by
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> refine ⟨(Stage.accepts ..).mpr ⟨?_,rfl⟩,rfl⟩ <;> constructor

-- spec: perm.fungible.builtin
theorem components (ts : List Ty) :
    (stage env).check (.tuple ts) = .ok (.tuple ts) ↔
      ∀ t ∈ ts, (stage env).check t = .ok t := by
  have iff (t : Ty) : (stage env).check t = .ok t ↔ Has env t :=
    (Stage.accepts ..).trans ⟨And.left,fun h => ⟨h,rfl⟩⟩
  simp only [iff]
  exact ⟨fun h => by cases h; assumption,.tuple⟩

-- spec: perm.fungible.builtin
theorem unit : (stage env).check (.tuple []) = .ok (.tuple []) := by
  rw [Stage.accepts]; exact ⟨.tuple (fun _ m => by cases m),rfl⟩

-- spec: perm.fungible.builtin
theorem proof_and_shares (c a v w p : Nat) :
    let t : Ty := .tuple [.atom (.proof p),.tuple [.atom (.share c a v),.atom (.share c a w)]]
    (stage env).check t = .ok t ∧ needsDeclaration t = false := by
  refine ⟨(Stage.accepts ..).mpr ⟨(inferred ..).mp ?_,rfl⟩,rfl⟩
  simp [inferLaw,known]

-- spec: perm.fungible.builtin
theorem undeclared (h : env.declared (.structureType x) = false) :
    (stage env).check (.atom (.structureType x)) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩
  have eq := (only_declared env _ .struct).mp ok
  rw [h] at eq; cases eq

end Reference.Validity.ScopeTupleLaw
