import Reference.Validity.PartContent

/-! Work after typing and resolving the index operands. A proof token
is looked up against the actual obligation. Proof search and admissible
operand widths are separate judgments. -/
namespace Reference.Validity.PartProjection
open BundleIndex PartContent PartCover
open BundleAlias (Length upper)

-- spec: core.check.element
inductive Parent where
  | array (elem : Nat) (n : Length)
  | slice (elem : Nat)
  | other | unavailable

-- spec: core.check.element
inductive Target : Parent → Nat → Option Length → Prop where
  | array : Target (.array t n) t (some n)
  | slice : Target (.slice t) t none

-- spec: core.check.element
def inspect : Parent → Except Unit (Nat × Option Length)
  | .array t n => .ok (t,some n)
  | .slice t => .ok (t,none)
  | _ => .error ()

-- spec: core.check.element
theorem inspected (p : Parent) (t : Nat) (n : Option Length) :
    inspect p = .ok (t,n) ↔ Target p t n := by
  constructor
  · cases p <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: core.check.element
inductive Limit where
  | fixed (n : Term)
  | length (p : Expr)

-- spec: core.check.element
def limit (n : Option Length) (p : Expr) : Limit :=
  match n with
  | some k => .fixed (upper k)
  | none => .length p

-- spec: core.check.element
inductive Claim where
  | lt (i : Term) (n : Limit)
  | ordered (a b : Term) (n : Limit)

-- spec: core.check.element
inductive Selector where
  | element (i : Term)
  | part (a b : Term)

-- spec: core.check.element
structure Input where
  parent : Parent
  content : Expr
  selector : Selector
  proof : Nat

-- spec: core.check.element
inductive Output where
  | element (t : Nat) (item : Expr)
  | slice (t : Nat) (items : Expr)

-- spec: core.check.element
abbrev Evidence := Nat → Claim → Bool

variable (ok : Evidence)

-- spec: core.check.element
inductive Projects : Input → Output → Prop where
  | index : Target x t n → ok h (.lt i (limit n p)) = true →
      Projects ⟨x,p,.element i,h⟩ (.element t (.index (list n p) i))
  | covered : Target x t n → ok h (.ordered a b (limit n p)) = true → Whole n a b →
      Projects ⟨x,p,.part a b,h⟩ (.slice t (.elements p))
  | ordinary : Target x t n → ok h (.ordered a b (limit n p)) = true → ¬ Whole n a b →
      Projects ⟨x,p,.part a b,h⟩ (.slice t (.interval (list n p) a b))

-- spec: core.check.element
def resolve (i : Input) : Except Unit Output := do
  let (t,n) ← inspect i.parent
  let length := limit n i.content
  match i.selector with
  | .element j =>
    if ok i.proof (.lt j length) then .ok (.element t (.index (list n i.content) j))
    else .error ()
  | .part a b =>
    if ok i.proof (.ordered a b length) then .ok (.slice t (range n i.content a b))
    else .error ()

-- spec: core.check.element
theorem resolved (i : Input) (o : Output) :
    resolve ok i = .ok o ↔ Projects ok i o := by
  constructor
  · rw [resolve,bind_ok]
    rintro ⟨⟨t,n⟩,base,res⟩
    have target := (inspected ..).mp base
    rcases i with ⟨x,p,idx,h⟩
    cases idx with
    | element j =>
      simp only [guard_success,Except.ok.injEq] at res
      obtain ⟨pr,rfl⟩ := res
      exact .index target pr
    | part a b =>
      simp only [guard_success,Except.ok.injEq] at res
      obtain ⟨pr,rfl⟩ := res
      cases e : covers n a b with
      | true =>
        have c := (covering ..).mp e
        rw [whole _ c]
        exact .covered target pr c
      | false =>
        have c : ¬ Whole n a b := fun h => Bool.noConfusion (e.symm.trans ((covering ..).mpr h))
        rw [ordinary _ c]
        exact .ordinary target pr c
  · intro h
    rw [resolve,bind_ok]
    cases h with
    | index base pr =>
      exact ⟨_,(inspected ..).mpr base,by simp [pr]⟩
    | covered base pr c =>
      exact ⟨_,(inspected ..).mpr base,by simp [pr,whole _ c]⟩
    | ordinary base pr c =>
      exact ⟨_,(inspected ..).mpr base,by simp [pr,ordinary _ c]⟩

-- spec: core.check.element
def stage : Stage Input Output Unit := Stage.ofDecision (resolve ok) (Projects ok) (resolved ok)

-- spec: core.check.element
theorem required (x : Parent) (p : Expr) (s : Selector) (h : Nat) :
    resolve (fun _ _ => false) ⟨x,p,s,h⟩ = .error () := by
  cases x <;> cases s <;> rfl

end Reference.Validity.PartProjection
