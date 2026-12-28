import Reference.Validity.BlockMemory
import Reference.Validity.Equivalence

/-! The proof supplied to offset ranges over the Corp's books with
every compatible remainder of its stakes. Its raw memory projection
retains exactly the block facts used by the bounds obligation. -/
namespace Reference.Validity.ClaimOffset
open Proverb.Machine PointerSpace BlockMemory Reference.Validity.Equivalence

-- spec: ptr.offset
structure Books (M S : Type) where
  memory : M → Raw.Mem
  join : S → S → S
  accepts : M → S → Prop

variable {M S : Type} (k : Books M S) (stake : S) (p : Loc) (size i : Nat)

-- spec: ptr.offset
def Within : Prop :=
  ∀ m rest, k.accepts m (k.join stake rest) →
    Inside (k.memory m) (elem p size i).block size

-- spec: ptr.offset mem.model
theorem required : Within k stake p size i ↔ ∀ m rest, k.accepts m (k.join stake rest) →
    ∃ b, (k.memory m).live p.block.blk = some b ∧
      p.block.off + size * (i+1) ≤ b.size := by
  unfold Within
  simp only [live,elem,Nat.mul_succ,← Nat.add_assoc]

-- spec: ptr.offset
def submit (proof : Body (Within k stake p size i)) : Except Unit (Loc × S) :=
  match proof.diagnostic with
  | none => .ok (elem p size i,stake)
  | some _ => .error ()

-- spec: ptr.offset
def Valid (proof : Body (Within k stake p size i)) (out : Loc × S) :=
  Supplies proof ∧ out.1 = elem p size i ∧ out.2 = stake

-- spec: ptr.offset
theorem submitted (proof : Body (Within k stake p size i)) (out : Loc × S) :
    submit k stake p size i proof = .ok out ↔ Valid k stake p size i proof out := by
  rcases out with ⟨q,s⟩
  simp only [submit,Valid,body_verdict]
  cases proof.diagnostic <;> simp [eq_comm]

-- spec: ptr.offset
def stage : Stage (Body (Within k stake p size i)) (Loc × S) Unit :=
  Stage.ofDecision (submit k stake p size i) (Valid k stake p size i) (submitted k stake p size i)

-- spec: ptr.offset
theorem possible : (∃ proof out, submit k stake p size i proof = .ok out) ↔
    Within k stake p size i := by
  constructor
  · rintro ⟨proof,out,h⟩
    cases ((submitted ..).mp h).1 with | proved term => exact term
  · exact fun h => ⟨.proved h,_,rfl⟩

-- spec: ptr.offset
theorem missing :
    submit k stake p size i .missing = .error () ∧
    submit k stake p size i .invalid = .error () := ⟨rfl,rfl⟩

-- spec: ptr.offset mem.model
theorem in_block {proof : Body (Within k stake p size i)} {out : Loc × S}
    (ok : submit k stake p size i proof = .ok out)
    (m : M) (rest : S) (accepts : k.accepts m (k.join stake rest)) :
    out.2 = stake ∧ out.1.block.blk = p.block.blk ∧
    locate (k.memory m) size out.1.block = .ok (raw out.1.block) := by
  obtain ⟨_,same,kept⟩ := (submitted ..).mp ok
  have inside := (possible ..).mp ⟨_,_,ok⟩ m rest accepts
  rw [same]
  exact ⟨kept,rfl,(located ..).mpr ⟨inside,rfl⟩⟩

/- An implementation owes a non-null representation for every returned
pointer. Spell out the exact condition on a placement independently
of the logical bounds obligation at the call. -/
-- spec: ptr.offset mem.addr types.ptr
theorem realization (w : Placement) (q : Loc) :
    (∃ r : Ptr w, r.val = q) ↔ 0 < (addr w q).val := by
  constructor
  · rintro ⟨r,rfl⟩; exact r.property
  · exact fun h => ⟨⟨q,h⟩,rfl⟩

-- spec: ptr.offset mem.model types.ptr
theorem realized (w : Placement) (source : Ptr w)
    {proof : Body (Within k stake source.val size i)} {out : Loc × S}
    (ok : submit k stake source.val size i proof = .ok out)
    (m : M) (rest : S) (accepts : k.accepts m (k.join stake rest))
    (placed : ∀ a, Inside (k.memory m) a size → 0 < (place w a).val) :
    ∃ r : Ptr w, r.val = out.1 ∧ r.val = elem source.val size i ∧
      r.val.block.blk = source.val.block.blk ∧ out.2 = stake := by
  obtain ⟨kept,blk,loc⟩ := in_block _ _ _ _ _ ok m rest accepts
  have room := ((located ..).mp loc).1
  exact ⟨⟨out.1,placed _ room⟩,rfl,((submitted ..).mp ok).2.1,blk,kept⟩

end Reference.Validity.ClaimOffset
