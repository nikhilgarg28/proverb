import Reference.Validity.PeriodAs
import Reference.Validity.Traversal

/-! Apply the ordinary pattern judgment only to the suffix selected by the head parser. A typed component pattern denotes the names it binds, possibly none. The returned values remain in entry order. -/
namespace Reference.Validity.PeriodPattern
open PeriodAs

-- spec: ops.using.as ops.using.head
abbrev Binders := List (Option Nat)
-- spec: ops.using.as ops.using.head
abbrev Parser := Stage (List Token) Binders Unit

variable {V : Type}

-- spec: ops.using.as ops.using.head
def attach (names : Binders) (vs : List V) :=
  (names.zip vs).filterMap fun (n,v) => n.map (·,v)

-- spec: ops.using.as ops.using.head
inductive Matches : Binders → List V → List (Nat × V) → Prop where
  | nil : Matches [] [] []
  | skip : Matches ns xs out → Matches (none :: ns) (x :: xs) out
  | keep : Matches ns xs out → Matches (some n :: ns) (x :: xs) ((n,x) :: out)

-- spec: ops.using.as ops.using.head
theorem matched (ns : Binders) (vs : List V) (out : List (Nat × V)) :
    ns.length = vs.length ∧ attach ns vs = out ↔ Matches ns vs out := by
  constructor
  · rintro ⟨h,rfl⟩
    induction ns generalizing vs with
    | nil => cases vs <;> first | exact .nil | cases h
    | cons n ns ih =>
      cases vs with
      | nil => cases h
      | cons v vs =>
        have m := ih vs (Nat.succ.inj h)
        cases n
        · exact .skip m
        · exact .keep m
  · intro m
    induction m with
    | nil => exact ⟨rfl,rfl⟩
    | skip _ ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩
    | keep _ ih => exact ⟨congrArg Nat.succ ih.1,congrArg (List.cons _) ih.2⟩

-- spec: ops.using.as ops.using.head
structure Output (V : Type) where
  operand : List Token
  names : List (Nat × V)

variable (parse : Parser) (vs : List V)

-- spec: ops.using.as ops.using.head
def bind (q : Parts) : Except Unit (Output V) :=
  match q.pattern with
  | none => .ok ⟨q.head,[]⟩
  | some ts => do
    let ns ← parse.check ts
    if ns.length = vs.length then return ⟨q.head,attach ns vs⟩ else .error ()

-- spec: ops.using.as ops.using.head
def Valid (q : Parts) (o : Output V) :=
  q.head = o.operand ∧ match q.pattern with
    | none => o.names = []
    | some ts => ∃ ns, parse.valid ts ns ∧ Matches ns vs o.names

-- spec: ops.using.as ops.using.head
theorem bound (q : Parts) (o : Output V) : bind parse vs q = .ok o ↔ Valid parse vs q o := by
  rcases q with ⟨h,_|ts⟩
  · cases o; simp [bind,Valid,eq_comm]
  · simp only [bind,Valid,bind_ok,Stage.accepts,guard_success,pure,Except.pure,
      Except.ok.injEq,← matched]
    constructor
    · rintro ⟨ns,ok,len,rfl⟩; exact ⟨rfl,ns,ok,len,rfl⟩
    · rintro ⟨eq,ns,ok,len,rest⟩
      exact ⟨ns,ok,len,by rw [eq,rest]⟩

-- spec: ops.using.as ops.using.head
def stage := Stage.ofDecision (bind parse vs) (Valid parse vs) (bound parse vs)

-- spec: ops.using.as ops.using.head
def pipeline := PeriodAs.stage.thenDo (stage parse vs)

-- spec: ops.using.as ops.using.head
theorem boundary (pre ts : List Token) (free : Token.asMark ∉ pre) (o : Output V) :
    (pipeline parse vs).check (pre ++ .asMark :: ts) = .ok o ↔
      pre = o.operand ∧ ∃ ns, parse.valid ts ns ∧ Matches ns vs o.names := by
  rw [Stage.accepts]
  change (∃ q, Exact (pre ++ .asMark :: ts) q ∧ Valid parse vs q o) ↔ _
  simp only [← exact_split,show split (pre ++ .asMark :: ts) = _ from first pre (some ts) free,
    exists_eq_left',Valid]

-- spec: ops.using.as ops.using.head
theorem wrong (pre ts : List Token) (free : Token.asMark ∉ pre)
    (bad : parse.rejects ts ()) :
    (pipeline parse vs).check (pre ++ .asMark :: ts) = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨⟨pre,some ts⟩,(exact_split ..).mp (first pre (some ts) free),?_⟩
  rintro ⟨_,_,ns,ok,_⟩
  exact parse.exclusive ok bad

-- spec: ops.using.as ops.using.head
theorem omitted (pre : List Token) (free : Token.asMark ∉ pre) :
    (pipeline parse vs).check pre = .ok ⟨pre,[]⟩ := by
  rw [Stage.accepts]
  exact ⟨⟨pre,none⟩,⟨free,(List.append_nil pre).symm⟩,rfl,rfl⟩

-- spec: ops.using.as ops.using.head
theorem skipped (v w : V) : Matches [none,some 3] [v,w] [(3,w)] ∧
    ¬∃ out, Matches [some 3] [v,w] out :=
  ⟨.skip (.keep .nil),fun ⟨_,h⟩ => by cases (matched ..).mpr h |>.1⟩

end Reference.Validity.PeriodPattern
