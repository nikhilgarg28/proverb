import Reference.Validity.Traversal

/-! The common type production between bars, after recognizing the
separators, nested type subtrees and bound paths. A bare bang at the
end of an entry has its own token case. An attribute, a dangling
separator, a missing arrow body or a contract is still visible here.
No path resolution or expectation participates in parsing. -/
namespace Reference.Validity.BarSyntax

-- spec: syntax.any.type fn.closure.type
inductive Ty where
  | node (id : Nat)
  | never

-- spec: syntax.any.type
inductive Mark where
  | plain | optional | negative

-- spec: syntax.any.type
structure Bound where
  mark : Mark
  type : Ty
  bindings : List (Nat × Ty)

-- spec: syntax.any.type
inductive Tail where
  | missing
  | bang
  | bound (b : Bound)

-- spec: syntax.any.type
structure Raw where
  attributePresent : Bool
  name : Option Nat
  initial : List Bound
  last : Tail

-- spec: syntax.any.type fn.closure.type
abbrev Entry := Option Nat × List Bound

-- spec: syntax.any.type
def parse : Raw → Except Unit Entry
  | ⟨false,n,bs,.bang⟩ => .ok (n,bs ++ [⟨.plain,.never,[]⟩])
  | ⟨false,n,bs,.bound b⟩ => .ok (n,bs ++ [b])
  | _ => .error ()

-- spec: syntax.any.type
inductive Parses : Raw → Entry → Prop where
  | never : Parses ⟨false,n,bs,.bang⟩ (n,bs ++ [⟨.plain,.never,[]⟩])
  | bound : Parses ⟨false,n,bs,.bound b⟩ (n,bs ++ [b])

-- spec: syntax.any.type
theorem parsed (x : Raw) (e : Entry) : parse x = .ok e ↔ Parses x e := by
  constructor
  · rcases x with ⟨_|_,_,_,_|_|_⟩ <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: syntax.any.type fn.closure.type
inductive EndMark where
  | none | arrow (result : Ty) | dangling | needs | gives

-- spec: syntax.any.type fn.closure.type syntax.type
structure Bars where
  entries : List Raw
  comma : Bool
  ending : EndMark

-- spec: syntax.any.type fn.closure.type syntax.type
structure Header where
  entries : List Entry
  result : Option Ty

-- spec: syntax.any.type fn.closure.type
inductive Ends : EndMark → Option Ty → Prop where
  | none : Ends .none none
  | arrow : Ends (.arrow r) (some r)

-- spec: syntax.any.type fn.closure.type
def finish : EndMark → Except Unit (Option Ty)
  | .none => .ok none
  | .arrow r => .ok (some r)
  | _ => .error ()

-- spec: syntax.any.type fn.closure.type
theorem ended (m : EndMark) (r : Option Ty) : finish m = .ok r ↔ Ends m r := by
  constructor
  · cases m <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: syntax.any.type fn.closure.type syntax.type
def Valid (b : Bars) (h : Header) :=
  (b.comma = true → b.entries ≠ []) ∧ Each Parses b.entries h.entries ∧ Ends b.ending h.result

-- spec: syntax.any.type fn.closure.type syntax.type
def read (b : Bars) : Except Unit Header := do
  if b.comma && b.entries.isEmpty then .error ()
  else
    let es ← b.entries.mapM parse
    let r ← finish b.ending
    return ⟨es,r⟩

-- spec: syntax.any.type fn.closure.type syntax.type
theorem accepted (b : Bars) (h : Header) :
    read b = .ok h ↔ Valid b h := by
  rcases h with ⟨es,r⟩
  simp only [read,exclude_success,Bool.and_eq_true,List.isEmpty_iff,not_and,
    bind_ok,traverse parse Parses _ (fun x _ => parsed x),ended,pure,Except.pure,
    Except.ok.injEq,Header.mk.injEq,Valid]
  constructor
  · rintro ⟨a,_,p,_,q,rfl,rfl⟩; exact ⟨a,p,q⟩
  · rintro ⟨a,p,q⟩; exact ⟨a,_,p,_,q,rfl,rfl⟩

-- spec: syntax.any.type fn.closure.type syntax.type
def stage := Stage.ofDecision read Valid accepted

-- spec: syntax.any.type fn.closure.type syntax.type
theorem no_blocks (b : Bars) (h : b.ending = .needs ∨ b.ending = .gives) :
    stage.check b = .error () := by
  rw [Stage.errors]
  change ¬ ∃ y, Valid b y
  rintro ⟨_,_,_,g⟩
  rcases h with h | h <;> rw [h] at g <;> cases g

end Reference.Validity.BarSyntax
