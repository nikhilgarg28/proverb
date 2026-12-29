import Reference.Validity.PointerReturn

/-! Erasing the ghost term and proof leaves a copy of the input word.
This fact neither identifies the source pointer nor governs the machine
instruction constraints imposed on the copy by core.asm.ptr.code. -/
namespace Reference.Validity.ReturnCases
open PointerSpace PointerCases AddressWitness PointerReturn

variable {w : Placement} {S : Type}

-- spec: core.rval.ptr
def exit (ty : Ty) : Context := ⟨.ptr,.exit,ty,some ty,true,true⟩

-- spec: core.rval.ptr mem.addr
theorem erased (r : Word) (s : S) (c : Context) (e : Evidence w r)
    (out : Option (Ptr w) × S) (valid : after c s e = .ok out) :
    Prod.map bits id out = (r,s) := by
  obtain ⟨⟨_,_,eq,_⟩,same⟩ := (result ..).mp valid
  exact Prod.ext eq.symm same

-- spec: core.rval.ptr mem.addr
theorem round_trip (p : Ptr w) (t : Nat) (s : S) :
    let r := addr w p.val
    AddressUse.resolve .input (.pointer p) = .ok (.inl r) ∧
    after (t := r) (exit ⟨t,false⟩) s (.named (some p) rfl) = .ok (some p,s) := by
  exact ⟨rfl,(result ..).mpr ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,.inr (by simp),rfl,rfl⟩,rfl⟩⟩

-- spec: core.rval.ptr mem.addr
theorem named (p q : Ptr w) (t : Nat) (s : S) (same : addr w p.val = addr w q.val) :
    after (t := addr w p.val) (exit ⟨t,false⟩) s (.named (some q) same) = .ok (some q,s) :=
  (result ..).mpr ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,.inr (by simp),same,rfl⟩,rfl⟩

-- spec: core.rval.ptr mem.addr
theorem null (w : Placement) (t : Nat) :
    admit (w := w) (t := 0) (exit ⟨t,true⟩) (.named none rfl) = .ok none ∧
    admit (w := w) (t := 0) (exit ⟨t,false⟩) (.named none rfl) = .error () := by
  simp [admit,exit,allowed,recover]

-- spec: core.rval.ptr
theorem unproved (w : Placement) (c : Context) (t : Word) :
    admit (w := w) (t := t) c .missing = .error () := by
  simp [admit,recover]

-- spec: core.rval.ptr gen.std.pointer mem.addr
theorem not_original :
    let p := cell 1 5
    let q := cell 2 6
    after (t := addr reused p.val) (exit ⟨8,false⟩) [p.val] (.named (some q) rfl) ≠
      .ok (some p,[p.val]) := by
  intro p q
  rw [named p q 8 [p.val] rfl]
  intro h
  exact not_loaded.2 (Option.some.inj (Prod.mk.inj (Except.ok.inj h)).1).symm

end Reference.Validity.ReturnCases
