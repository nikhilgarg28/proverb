import Reference.Validity.AliasKeys

/-! Binder shape over nonempty, resolved heads. Source names stand for fresh logical binders. An omitted pattern exposes no names and retains the entire ordered set of keys. -/
namespace Reference.Validity.AliasBinder
open AliasKeys

-- spec: ops.using.period.key ops.using.key
inductive Pattern where
  | omitted | single (name : Nat) | tuple (names : List Nat)
  | annotated | bounded | refutable

-- spec: ops.using.period.key ops.using.key
structure Output where
  keys : List Owner
  visible : List (Owner × Nat)

-- spec: ops.using.period.key ops.using.key
inductive Matches : List Owner → Pattern → Output → Prop where
  | hidden : Matches (x :: xs) .omitted ⟨x :: xs,[]⟩
  | one : Matches [x] (.single n) ⟨[x],[(x,n)]⟩
  | many : (x :: y :: xs).length = ns.length →
      Matches (x :: y :: xs) (.tuple ns) ⟨x :: y :: xs,(x :: y :: xs).zip ns⟩

-- spec: ops.using.period.key ops.using.key
def bind (p : Pattern) (ks : List Owner) : Except Unit Output :=
  match ks, p with
  | _ :: _, .omitted => .ok ⟨ks,[]⟩
  | [x], .single n => .ok ⟨ks,[(x,n)]⟩
  | _ :: _ :: _, .tuple ns =>
    if ks.length = ns.length then .ok ⟨ks,ks.zip ns⟩ else .error ()
  | _, _ => .error ()

-- spec: ops.using.period.key ops.using.key
theorem bound (p : Pattern) (ks : List Owner) (o : Output) :
    bind p ks = .ok o ↔ Matches ks p o := by
  constructor
  · unfold bind
    split
    · rintro ⟨⟩; exact .hidden
    · rintro ⟨⟩; exact .one
    · split
      · rintro ⟨⟩; exact .many (by assumption)
      · intro e; cases e
    · intro e; cases e
  · intro h
    cases h with
    | hidden => rfl
    | one => rfl
    | many eq => simp [bind,eq]

-- spec: ops.using.period.key ops.using.key
def stage (p : Pattern) := Stage.ofDecision (bind p) (fun ks => Matches ks p) (bound p)

-- spec: ops.using.period.key ops.using.key
def pipeline (p : Pattern) := AliasKeys.stage.thenDo (stage p)

-- spec: ops.using.period.key ops.using.key
theorem resolved (xs : List Component) (p : Pattern) (o : Output) :
    (pipeline p).check xs = .ok o ↔ Matches (groups xs) p o := by
  rw [Stage.accepts]
  change (∃ ks, Keeps [] (assign 0 xs) ks ∧ Matches ks p o) ↔ _
  simp only [← collected,groups,exists_eq_left']

-- spec: ops.using.period.key ops.using.key
theorem failure (xs : List Component) (p : Pattern) :
    (pipeline p).check xs = .error (.inr ()) ↔ ¬ ∃ o, Matches (groups xs) p o := by
  rw [Stage.errors]
  change (∃ ks, Keeps [] (assign 0 xs) ks ∧ ¬ ∃ o, Matches ks p o) ↔ _
  simp only [← collected,groups,exists_eq_left']

end Reference.Validity.AliasBinder
