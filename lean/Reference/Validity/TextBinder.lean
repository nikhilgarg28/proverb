import Reference.Validity.Traversal

/-! RFC 0028 revises the quantifiers in chapter 15. Project the
delimiter decision from the grammar, with each binder list and body
already recognized as a child. Other expression forms are separate. -/
namespace Reference.Validity.TextBinder

-- spec: syntax.expr text.search
inductive Kind where
  | universal | existential

-- spec: syntax.expr text.search
structure Formula where
  kind : Kind
  binders : List (Nat × Option Nat)
  body : Nat

-- spec: syntax.expr text.search
inductive Part where
  | keyword (q : Kind)
  | bar | dot
  | names (xs : List (Nat × Option Nat))
  | expression (e : Nat)

-- spec: syntax.expr text.search
def spelling (x : Formula) : List Part :=
  [.keyword x.kind,.bar,.names x.binders,.bar,.expression x.body]

-- spec: syntax.expr text.search
def parse : List Part → Except Unit Formula
  | [.keyword q,.bar,.names xs,.bar,.expression e] => .ok ⟨q,xs,e⟩
  | _ => .error ()

-- spec: syntax.expr text.search
theorem parsed (xs : List Part) (f : Formula) :
    parse xs = .ok f ↔ xs = spelling f := by
  constructor
  · unfold parse
    split <;> intro h <;> cases h
    rfl
  · rintro rfl; rfl

-- spec: syntax.expr text.search
def stage : Stage (List Part) Formula Unit :=
  Stage.ofDecision parse (fun xs f => xs = spelling f) parsed

-- spec: syntax.expr text.search
theorem bars (j natType body : Nat) :
    parse [.keyword .universal,.bar,.names [(j,some natType)],.bar,.expression body] =
      .ok ⟨.universal,[(j,some natType)],body⟩ ∧
      (∀ n i : Nat, i < n → i ≠ n) := ⟨rfl,fun _ _ => Nat.ne_of_lt⟩

-- spec: syntax.expr text.search
theorem dot (j natType body : Nat) :
    parse [.keyword .universal,.names [(j,some natType)],.dot,.expression body] =
      .error () := rfl

end Reference.Validity.TextBinder
