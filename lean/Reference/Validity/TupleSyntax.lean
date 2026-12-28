import Reference.Validity.SignatureRows

/-! One parenthesis boundary, after the surrounding grammar delimits
the comma-separated items and recognizes type subtrees. Retain a
missing token on either side of a colon. The entry for a grouped
type is independent of the type inside, including a logic arrow. -/
namespace Reference.Validity.TupleSyntax
open SignatureRows

-- spec: syntax.type.tuple.dependent
inductive Label where
  | absent
  | named (n : Nat)
  | missingName
  | missingColon

-- spec: syntax.type.tuple.dependent
abbrev Item := Label × Option (Part Nat)

-- spec: syntax.type.tuple.dependent
structure Group where
  items : List Item
  trailing : Bool

-- spec: syntax.type.tuple.dependent
def read : Item → Except Unit Row
  | (.absent,some t) => .ok ⟨none,t⟩
  | (.named n,some t) => .ok ⟨some n,t⟩
  | _ => .error ()

-- spec: syntax.type.tuple.dependent
inductive Component : Item → Row → Prop where
  | plain : Component (.absent,some t) ⟨none,t⟩
  | named : Component (.named n,some t) ⟨some n,t⟩

-- spec: syntax.type.tuple.dependent
theorem component (i : Item) (r : Row) : read i = .ok r ↔ Component i r := by
  constructor
  · rcases i with ⟨_|_|_|_,_|_⟩ <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: syntax.type.tuple.dependent syntax.type
inductive Form where
  | grouped (type : Part Nat)
  | components (rows : List Row)

-- spec: syntax.type.tuple.dependent syntax.type
def finish : List Row → Bool → Except Unit Form
  | [],true => .error ()
  | [],false => .ok (.components [])
  | x :: y :: xs,_ => .ok (.components (x :: y :: xs))
  | [x],true => .ok (.components [x])
  | [⟨none,t⟩],false => .ok (.grouped t)
  | [⟨some n,t⟩],false => .ok (.components [⟨some n,t⟩])

-- spec: syntax.type.tuple.dependent syntax.type
inductive Forms : List Row → Bool → Form → Prop where
  | empty : Forms [] false (.components [])
  | grouped : Forms [⟨none,t⟩] false (.grouped t)
  | named : Forms [⟨some n,t⟩] false (.components [⟨some n,t⟩])
  | one : Forms [x] true (.components [x])
  | many : Forms (x :: y :: xs) b (.components (x :: y :: xs))

-- spec: syntax.type.tuple.dependent syntax.type
theorem formed (xs : List Row) (b : Bool) (o : Form) :
    finish xs b = .ok o ↔ Forms xs b o := by
  constructor
  · rcases xs with _|⟨⟨_|_,t⟩,_|⟨_,_⟩⟩ <;> cases b <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: syntax.type.tuple.dependent syntax.type
def parse (x : Group) : Except Unit Form := do
  let xs ← x.items.mapM read
  finish xs x.trailing

-- spec: syntax.type.tuple.dependent syntax.type
def Valid (x : Group) (o : Form) :=
  ∃ xs, Each Component x.items xs ∧ Forms xs x.trailing o

-- spec: syntax.type.tuple.dependent syntax.type
theorem parsed (x : Group) (o : Form) : parse x = .ok o ↔ Valid x o := by
  rw [parse, bind_ok, Valid]
  simp only [traverse read Component x.items (fun i _ => component i),formed]

-- spec: syntax.type.tuple.dependent syntax.type
def stage := Stage.ofDecision parse Valid parsed

-- spec: syntax.type.tuple.dependent
theorem grouping (x : Group) (t : Part Nat) :
    Valid x (.grouped t) ↔ x = ⟨[(.absent,some t)],false⟩ := by
  rcases x with ⟨xs,b⟩
  constructor
  · rintro ⟨_,a,h⟩
    cases h
    cases a with
    | cons first rest => cases first; cases rest; rfl
  · rintro h; cases h; exact ⟨_,.cons .plain .nil,.grouped⟩

-- spec: syntax.type.tuple.dependent types.tuple.dependent
def write (x : Row) : Item :=
  (match x.name with | none => .absent | some n => .named n, some x.part)

-- spec: syntax.type.tuple.dependent types.tuple.dependent
theorem written (xs : List Row) : Each Component (xs.map write) xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih =>
    refine .cons ?_ ih
    rcases x with ⟨_|_,t⟩
    · exact .plain
    · exact .named

-- spec: syntax.type.tuple.dependent types.tuple.dependent
theorem roundtrip (xs : List Row) :
    stage.check ⟨xs.map write,!xs.isEmpty⟩ = .ok (.components xs) := by
  rw [Stage.accepts]
  refine ⟨_,written xs,?_⟩
  rcases xs with _|⟨x,_|⟨y,ys⟩⟩
  · exact .empty
  · exact .one
  · exact .many

end Reference.Validity.TupleSyntax
