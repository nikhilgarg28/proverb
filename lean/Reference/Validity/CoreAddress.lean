import Reference.Validity.AddressUse

/-! A resolved source input supplies a named pointer or a runtime
pointer value. Forming addr uses that pointer without looking up the
contents of the place that it names. -/
namespace Reference.Validity.CoreAddress
open PointerSpace AddressUse

-- spec: core.rval.addr core.asm.mem.ptr types.ptr
inductive Payload (w : Placement) where
  | pointer (p : Ptr w)
  | optional (p : Option (Ptr w))

variable {w : Placement}

-- spec: core.rval.addr core.asm.mem.ptr types.ptr
def Payload.content : Payload w → Option (Ptr w)
  | .pointer p => some p
  | .optional q => q

-- spec: core.rval.addr
inductive Source (w : Placement) where
  | named (p : Ptr w)
  | value (q : Payload w)
  | unavailable

-- spec: core.rval.addr
def term : Source w → Option (Query w)
  | .named p | .value (.pointer p) => some (.pointer p)
  | .value (.optional q) => some (.nullable q)
  | .unavailable => none

-- spec: core.rval.addr mem.addr
def lower (phase : Phase) (s : Source w) : Except Unit Word :=
  match phase,term s with
  | .input,some q =>
    match resolve .input q with
    | .ok (.inl a) => .ok a
    | _ => .error ()
  | _,_ => .error ()

-- spec: core.rval.addr
def Input (s : Source w) (a : Word) : Prop :=
  match s with
  | .named p => a = addr w p.val
  | .value v => a = bits v.content
  | .unavailable => False

-- spec: core.rval.addr mem.addr
theorem lowered (phase : Phase) (s : Source w) (a : Word) :
    lower phase s = .ok a ↔ phase = .input ∧ Input s a := by
  cases s with
  | value v =>
    cases v <;> cases phase <;> simp [Input,lower,term,resolve,Payload.content,bits,eq_comm]
  | _ => cases phase <;> simp [Input,lower,term,resolve,eq_comm]

-- spec: core.rval.addr mem.addr
theorem logical (phase : Phase) (s : Source w) (a : Word) :
    lower phase s = .ok a ↔ phase = .input ∧
      ∃ q, term s = some q ∧ resolve .logic q = .ok (.inl a) := by
  cases s with
  | value v => cases v <;> cases phase <;> simp [lower,term,resolve]
  | _ => cases phase <;> simp [lower,term,resolve]

-- spec: core.rval.addr
def stage (w : Placement) (phase : Phase) : Stage (Source w) Word Unit :=
  Stage.ofDecision (lower phase) (fun s a => phase = .input ∧ Input s a) (lowered phase)

-- spec: core.rval.addr
abbrev Registers := Nat → Option Word

variable {S : Type} (s : S) (regs : Registers) (n : Nat)

-- spec: core.rval.addr
def assign (regs : Registers) (n : Nat) (a : Word) : Registers :=
  fun i => if i = n then some a else regs i

-- spec: core.rval.addr
def Valid (a : Word) (out : Registers × S) :=
  out.1 n = some a ∧ (∀ j, j ≠ n → out.1 j = regs j) ∧ out.2 = s

-- spec: core.rval.addr
theorem assigned (a : Word) (out : Registers × S) :
    (assign regs n a,s) = out ↔ Valid s regs n a out := by
  constructor
  · rintro rfl
    exact ⟨by simp [assign],fun j h => by simp [assign,h],rfl⟩
  · rintro ⟨atN,others,kept⟩
    refine Prod.ext (funext fun j => ?_) kept.symm
    by_cases h : j = n
    · subst j; simp [assign,atN]
    · simp [assign,h,others j h]

-- spec: core.rval.addr
def setStage : Stage Word (Registers × S) Empty where
  check a := .ok (assign regs n a,s)
  valid := Valid s regs n
  rejects _ _ := False
  accepts a out := by rw [Except.ok.injEq]; exact assigned s regs n a out
  errors _ e := nomatch e

-- spec: core.rval.addr
def pipeline (w : Placement) (phase : Phase) :=
  (stage w phase).thenDo (setStage s regs n)

-- spec: core.rval.addr types.ptr
theorem loaded (phase : Phase) (q : Source w) (out : Registers × S) :
    (pipeline s regs n w phase).check q = .ok out ↔
      ∃ a, (phase = .input ∧ Input q a) ∧ Valid s regs n a out :=
  Stage.accepts ..

-- spec: core.rval.addr types.ptr
theorem preserves (phase : Phase) (q : Source w) (out : Registers × S)
    (h : (pipeline s regs n w phase).check q = .ok out) (rights : S → List Loc) :
    out.2 = s ∧ rights out.2 = rights s := by
  obtain ⟨_,_,_,_,same⟩ := (loaded ..).mp h
  exact ⟨same,congrArg rights same⟩

end Reference.Validity.CoreAddress
