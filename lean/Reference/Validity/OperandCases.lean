import Reference.Validity.PointerValue
import Reference.Validity.PlacedOrder

/-! Project earlier place checks to the reads they authorized. Distinguish
the right to read the slot holding the pointer from any right to the
referent. The instruction only sees an address. -/
namespace Reference.Validity.OperandCases
open PointerSpace CoreAddress PointerOperand

-- spec: core.asm.mem.ptr
structure Prior (w : Placement) (S : Type) where
  state : S
  allowed : Form → Access → Option (Payload w)

-- spec: core.asm.mem.ptr
def read (w : Placement) (S : Type) (form : Form) (mode : Access) :
    Stage (Prior w S) (Payload w × S) Unit :=
  Stage.ofDecision
    (fun i => match i.allowed form mode with
      | none => .error ()
      | some p => .ok (p,i.state))
    (fun i out => i.allowed form mode = some out.1 ∧ out.2 = i.state)
    (by
      intro i out
      cases out
      cases i.allowed form mode <;> simp [eq_comm])

variable {w : Placement} {S : Type} (i : Prior w S) (form : Form)

-- spec: core.asm.mem.ptr
theorem loaded (op : Instruction) (out : Argument × Payload w × S) :
    (PointerOperand.pipeline (read w S) form op).check i = .ok out ↔
      (i.allowed form op.mode = some out.2.1 ∧ out.2.2 = i.state) ∧
      Parameter op out.2.1 out.1 :=
  accepted ..

-- spec: core.asm.mem.ptr
theorem unavailable (op : Instruction) (denied : i.allowed form op.mode = none) :
    (PointerOperand.pipeline (read w S) form op).check i = .error (.inl ()) := by
  simp [PointerOperand.pipeline,Stage.thenDo,read,Stage.ofDecision,Except.mapError,denied]

variable (p q : Ptr w)

-- spec: core.asm.mem.ptr types.ptr core.rval.ptr
theorem pointer (t : Nat) (ok : i.allowed .addressed .shared = some (.pointer p)) :
    let a := addr w p.val
    (PointerOperand.pipeline (read w S) .addressed ⟨64,.u64,.shared⟩).check i =
      .ok (.set a,.pointer p,i.state) ∧
    PointerReturn.after (t := a) (ReturnCases.exit ⟨t,false⟩) i.state (.named (some p) rfl) =
      .ok (some p,i.state) :=
  ⟨(loaded ..).mpr ⟨⟨ok,rfl⟩,rfl,rfl,.inr ⟨rfl,rfl⟩⟩,
    (ReturnCases.round_trip p t i.state).2⟩

-- spec: core.asm.mem.ptr types.ptr
theorem nullable (opt : Option (Ptr w)) (ok : i.allowed form .shared = some (.optional opt)) :
    (PointerOperand.pipeline (read w S) form ⟨64,.u64,.shared⟩).check i =
      .ok (.set (opt.elim 0 (fun x => addr w x.val)),.optional opt,i.state) := by
  apply (loaded ..).mpr
  exact ⟨⟨ok,rfl⟩,rfl,rfl,.inr ⟨rfl,by cases opt <;> rfl⟩⟩

-- spec: core.asm.mem.ptr
theorem localValue (ok : i.allowed .frame .byValue = some (.pointer p)) :
    (PointerOperand.pipeline (read w S) .frame ⟨64,.u64,.byValue⟩).check i =
      .ok (.word (addr w p.val),.pointer p,i.state) :=
  (loaded ..).mpr ⟨⟨ok,rfl⟩,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

-- spec: core.asm.mem.ptr types.ptr
theorem no_right (j : Prior w (List Loc)) (ok : j.allowed form .shared = some (.pointer p))
    (absent : p.val ∉ j.state) :
    ∃ out, (PointerOperand.pipeline (read w (List Loc)) form ⟨64,.u64,.shared⟩).check j =
      .ok out ∧ out.1 = .set (addr w p.val) ∧
        PointerIdentity.access out.2.2 p.val = .error () := by
  refine ⟨(.set (addr w p.val),.pointer p,j.state),
    (loaded ..).mpr ⟨⟨ok,rfl⟩,rfl,rfl,.inr ⟨rfl,rfl⟩⟩,rfl,?_⟩
  simp [PointerIdentity.access,absent]

-- spec: core.asm.mem.ptr
theorem refused (op : Instruction) (v : Payload w) (ok : i.allowed form op.mode = some v)
    (why : op.addressBits ≠ 64 ∨ op.reads ≠ .u64 ∨ op.mode = .mutable) :
    (PointerOperand.pipeline (read w S) form op).check i = .error (.inr ()) := by
  simp [PointerOperand.pipeline,Stage.thenDo,read,readStage,Stage.ofDecision,Except.mapError,ok,fetch,
    (denied op v).mpr why,Functor.map,Except.map]

-- spec: core.asm.mem.ptr
theorem half (v : Payload w) (ok : i.allowed form .shared = some v) :
    (PointerOperand.pipeline (read w S) form ⟨64,.other,.shared⟩).check i = .error (.inr ()) :=
  refused i form _ v ok (.inr (.inl (by decide)))

-- spec: mem.model types.ptr
theorem copy_snapshot (s : S) :
    PointerIdentity.copy p s = (p,s) ∧ (PointerIdentity.copy p s).1.val.cell = p.val.cell ∧
    PointerOrder.word w (PointerIdentity.copy p s).1 = PointerOrder.word w p :=
  PointerIdentity.copied ..

-- spec: mem.model gen.std.pointer
theorem ordered (t : Nat) :
    let run := (PointerCall.pipeline (PointerCases.args p q [])).check
    ∃ out, PlacedOrder.execute ⟨8,8,by decide⟩ (p,q) = .ok out ∧
      run (.compare (.data t) (.data t) .partialEq) = .ok (.inl out.1,[]) ∧
      run (.compare (.data t) (.data t) .partialOrd) = .ok (.inr (some out.2),[]) :=
  ⟨_,PlacedOrder.all_pairs _ rfl p q,PointerCases.without_rights p q t⟩

-- spec: mem.model
theorem cross (t u : Nat) (neq : t ≠ u) (g : TupleCatalog.Runtime) :
    (PointerCall.pipeline (PointerCases.args p q [])).check
      (.compare (.data t) (.data u) g) = .error (.inl ()) :=
  PointerCases.cross p q t u neq g

end Reference.Validity.OperandCases
