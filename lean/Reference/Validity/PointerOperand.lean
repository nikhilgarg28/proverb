import Reference.Validity.CoreAddress

/-! Adapt an ordinary checked read of a whole place to the pointer
operand of chapter 158. Each addressing form supplies its own previous
stage, which has to establish readability and its addressing rules.
This rule cannot supply or bypass that stage. -/
namespace Reference.Validity.PointerOperand
open PointerSpace CoreAddress

-- spec: core.asm.mem.ptr
inductive Access where
  | byValue | shared | mutable
  deriving DecidableEq

-- spec: core.asm.mem.ptr
inductive Reader where
  | u64 | other
  deriving DecidableEq

-- spec: core.asm.mem.ptr
structure Instruction where
  addressBits : Nat
  reads : Reader
  mode : Access

-- spec: core.asm.mem.ptr
inductive Argument where
  | word (a : Word)
  | set (a : Word)

-- spec: core.asm.mem.ptr
inductive Form where
  | frame | addressed

variable {w : Placement} {S I E : Type}

-- spec: core.asm.mem.ptr
def adapt (op : Instruction) (v : Payload w) : Except Unit Argument :=
  if op.addressBits = 64 ∧ op.reads = .u64 then
    let a := bits v.content
    match op.mode with
    | .byValue => .ok (.word a)
    | .shared => .ok (.set a)
    | .mutable => .error ()
  else .error ()

-- spec: core.asm.mem.ptr
def Parameter (op : Instruction) (v : Payload w) (o : Argument) :=
  op.addressBits = 64 ∧ op.reads = .u64 ∧
    (op.mode = .byValue ∧ o = .word (bits v.content) ∨
     op.mode = .shared ∧ o = .set (bits v.content))

-- spec: core.asm.mem.ptr
theorem adapted (op : Instruction) (v : Payload w) (o : Argument) :
    adapt op v = .ok o ↔ Parameter op v o := by
  rcases op with ⟨n,r,m⟩
  by_cases h : n = 64 <;> cases r <;> cases m <;> simp [adapt,Parameter,h,eq_comm]

-- spec: core.asm.mem.ptr
def stage (w : Placement) (op : Instruction) : Stage (Payload w) Argument Unit :=
  Stage.ofDecision (adapt op) (Parameter op) (adapted op)

-- spec: core.asm.mem.ptr
theorem denied (op : Instruction) (v : Payload w) : adapt op v = .error () ↔
    op.addressBits ≠ 64 ∨ op.reads ≠ .u64 ∨ op.mode = .mutable := by
  rcases op with ⟨n,r,m⟩
  by_cases h : n = 64 <;> cases r <;> cases m <;> simp [adapt,h]

-- spec: core.asm.mem.ptr
def fetch (op : Instruction) (pair : Payload w × S) :=
  (fun d => (d,pair)) <$> adapt op pair.1

-- spec: core.asm.mem.ptr types.ptr
theorem fetched (op : Instruction) (pair : Payload w × S) (out : Argument × Payload w × S) :
    fetch op pair = .ok out ↔ Parameter op pair.1 out.1 ∧ out.2 = pair := by
  cases out
  simp only [fetch,← adapted]
  cases adapt op pair.1 <;> simp [Functor.map,Except.map,eq_comm]

-- spec: core.asm.mem.ptr
def readStage (w : Placement) (S : Type) (op : Instruction) :
    Stage (Payload w × S) (Argument × Payload w × S) Unit :=
  Stage.ofDecision (fetch op) (fun pair out => Parameter op pair.1 out.1 ∧ out.2 = pair)
    (fetched op)

variable (read : Form → Access → Stage I (Payload w × S) E) (form : Form) (op : Instruction)

-- spec: core.asm.mem.ptr
def pipeline := (read form op.mode).thenDo (readStage w S op)

-- spec: core.asm.mem.ptr
theorem accepted (input : I) (out : Argument × Payload w × S) :
    (pipeline read form op).check input = .ok out ↔
      (read form op.mode).valid input out.2 ∧ Parameter op out.2.1 out.1 := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨pair,ok,p,rfl⟩; exact ⟨ok,p⟩
  · exact fun h => ⟨_,h.1,h.2,rfl⟩

-- spec: core.asm.mem.ptr
theorem inherited (input : I) (e : E) :
    (pipeline read form op).check input = .error (.inl e) ↔
      (read form op.mode).rejects input e := Stage.errors ..

-- spec: core.asm.mem.ptr types.ptr
theorem unchanged (v : Payload w) (s : S) (out : Argument × Payload w × S)
    (ok : fetch op (v,s) = .ok out) (rights : S → List Loc) :
    out.2.1 = v ∧ out.2.2 = s ∧ rights out.2.2 = rights s := by
  obtain ⟨_,h⟩ := (fetched ..).mp ok
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

-- spec: core.asm.mem.ptr core.rval.addr mem.addr
theorem word (q : Payload w) (a : Word) :
    lower .input (.value q) = .ok a ↔
      adapt ⟨64,.u64,.byValue⟩ q = .ok (.word a) ∧
      adapt ⟨64,.u64,.shared⟩ q = .ok (.set a) := by
  rw [lowered]
  simp [Input,adapt,eq_comm]

end Reference.Validity.PointerOperand
