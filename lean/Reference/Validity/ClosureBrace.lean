import Reference.Validity.Stage

/-! Project the immediate token suffix to the four tokens of interest.
Strings, paths, other identifiers and similar non-delimiters contribute
ordinary tokens. A nested parenthesis can never close the outer list.
The context stack is innermost first, retaining heads and grouping. -/
namespace Reference.Validity.ClosureBrace

-- spec: syntax.closure.needs
inductive Token where
  | needs | left | right | brace | other

-- spec: syntax.closure.needs
inductive Head where
  | matchOn | ifTest | whileTest | forSource | usingSource

-- spec: syntax.closure.needs
inductive Frame where
  | head (h : Head) | parens | brackets

-- spec: syntax.closure.needs
inductive Followed : Nat → List Token → Prop where
  | outer : Followed 0 (.right :: .brace :: rest)
  | push : Followed (d+1) ts → Followed d (.left :: ts)
  | pop : Followed d ts → Followed (d+1) (.right :: ts)
  | name : Followed d ts → Followed d (.needs :: ts)
  | brace : Followed d ts → Followed d (.brace :: ts)
  | other : Followed d ts → Followed d (.other :: ts)

-- spec: syntax.closure.needs
def braceNext : List Token → Bool
  | .brace :: _ => true
  | _ => false

-- spec: syntax.closure.needs
def scan (d : Nat) : List Token → Bool
  | [] => false
  | .left :: ts => scan (d+1) ts
  | .right :: ts => match d with
    | 0 => braceNext ts
    | k+1 => scan k ts
  | _ :: ts => scan d ts

-- spec: syntax.closure.needs
theorem scanned (d : Nat) (ts : List Token) : scan d ts = true ↔ Followed d ts := by
  constructor
  · induction ts generalizing d with
    | nil => intro h; cases h
    | cons t ts ih =>
      cases t with
      | needs => exact fun h => .name (ih d h)
      | other => exact fun h => .other (ih d h)
      | brace => exact fun h => .brace (ih d h)
      | left => exact fun h => .push (ih _ h)
      | right =>
        cases d with
        | zero => rcases ts with _|⟨_|_|_|_|_,_⟩ <;> intro h <;> first | exact .outer | cases h
        | succ k => exact fun h => .pop (ih k h)
  · intro h; induction h <;> first | rfl | assumption

-- spec: syntax.closure.needs
inductive Starts : List Token → Prop where
  | list : Followed 0 ts → Starts (.needs :: .left :: ts)

-- spec: syntax.closure.needs
def immediate : List Token → Bool
  | .needs :: .left :: ts => scan 0 ts
  | _ => false

-- spec: syntax.closure.needs
theorem starts (ts : List Token) : immediate ts = true ↔ Starts ts := by
  constructor
  · rcases ts with _|⟨_|_|_|_|_,ts⟩ <;> try (intro h; cases h)
    rcases ts with _|⟨_|_|_|_|_,_⟩ <;> intro h <;> first | exact .list ((scanned ..).mp h) | cases h
  · intro h; cases h with
    | list s => exact (scanned ..).mpr s

-- spec: syntax.closure.needs
def Reserved (ctx : List Frame) : Prop := ∃ h fs, ctx = .head h :: fs

-- spec: syntax.closure.needs
def contract : List Frame → List Token → Bool
  | .head _ :: _, _ => false
  | _, ts => immediate ts

-- spec: syntax.closure.needs
theorem ownership (ctx : List Frame) (ts : List Token) :
    contract ctx ts = true ↔ Starts ts ∧ ¬Reserved ctx := by
  rcases ctx with _|⟨_|_|_,_⟩ <;> simp only [contract,starts,Reserved] <;> simp

-- spec: syntax.closure.needs
theorem external (h : Head) (fs : List Frame) (ts : List Token) :
    contract (.head h :: fs) ts = false := rfl

-- spec: syntax.closure.needs
theorem grouped (fs : List Frame) (ts : List Token) :
    contract (.parens :: fs) ts = immediate ts ∧
    contract (.brackets :: fs) ts = immediate ts := ⟨rfl,rfl⟩

-- spec: syntax.closure.needs
theorem first_close (ts : List Token) :
    scan 0 (.right :: .other :: ts) = false := rfl

end Reference.Validity.ClosureBrace
