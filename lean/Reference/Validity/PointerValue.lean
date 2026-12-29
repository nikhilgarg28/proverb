import Reference.Validity.CopyDepth
import Reference.Validity.ReturnCases
import Reference.Validity.PointerOperand

/-! A pointer value can be copied with no permission to read the
referent. Supply already usable permissions indexed by both type
and operation when checking a request to access the referent. -/
namespace Reference.Validity.PointerValue
open PointerSpace PointerIdentity Proverb.CoreSpec.Kernel

-- spec: types.ptr
structure Value (w : Placement) where
  ty : Ty
  ptr : Ptr w

variable {w : Placement} {S A : Type} (x : Value w) (s : S)

-- spec: types.ptr mem.cell.identity
def duplicate (x : Value w) (s : S) : Value w × Value w × S :=
  let result := copy x.ptr (x,s)
  (⟨x.ty,result.1⟩,result.2)

-- spec: types.ptr mem.cell.identity
theorem copies :
    CopyDepth.Atomic (.ptr x.ty) ∧ 0 < (addr w x.ptr.val).val ∧
    duplicate x s = (x,x,s) := ⟨.pointer,x.ptr.property,rfl⟩

variable (rights : S → Ty → A → List Loc) (action : A)

-- spec: types.ptr
def request (x : Value w) := access (rights s x.ty action) x.ptr.val

-- spec: types.ptr mem.cell.identity
theorem permitted (out : Loc) :
    request s rights action x = .ok out ↔
      x.ptr.val ∈ rights s x.ty action ∧ out = x.ptr.val :=
  exact_right ..

-- spec: types.ptr
def stage (w : Placement) : Stage (Value w) Loc Unit :=
  Stage.ofDecision (request s rights action)
    (fun x out => x.ptr.val ∈ rights s x.ty action ∧ out = x.ptr.val)
    (fun x => permitted x s rights action)

-- spec: types.ptr mem.cell.identity
theorem no_gain :
    let out := duplicate x s
    request out.2.2 rights action out.1 = request s rights action x ∧
    request out.2.2 rights action out.2.1 = request s rights action x :=
  ⟨rfl,rfl⟩

-- spec: types.ptr
theorem missing (noneHeld : x.ptr.val ∉ rights s x.ty action) :
    request s rights action x = .error () := by
  simp [request,access,noneHeld]

-- spec: types.ptr mem.model
theorem direct (t : Nat) (q : AddressUse.Query w) :
    PointerCall.select (.toInteger t) = .error () ∧
    PointerCall.select (.fromInteger t) = .error () ∧
    AddressUse.resolve .runtime q = .error () :=
  ⟨rfl,rfl,(AddressUse.no_cast q).1⟩

-- spec: types.ptr mem.model core.rval.ptr
theorem no_proof (t : Nat) (a : Word) (optional : Bool) :
    PointerReturn.admit (w := w) (t := a) (ReturnCases.exit ⟨t,optional⟩)
      .missing = .error () := ReturnCases.unproved ..

-- spec: types.ptr mem.model core.rval.ptr
theorem named_only (a : Word) (c : PointerReturn.Context) (e : AddressWitness.Evidence w a)
    (out : Option (Ptr w) × S) (yes : PointerReturn.after c s e = .ok out) :
    c.op = .ptr ∧ c.position = .exit ∧ out.2 = s ∧
      ∃ eq : a = bits out.1, e = .named out.1 eq := by
  obtain ⟨⟨⟨op,pos,_⟩,_,h⟩,same⟩ := (PointerReturn.result ..).mp yes
  exact ⟨op,pos,same,h⟩

end Reference.Validity.PointerValue
