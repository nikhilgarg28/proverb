import Reference.Validity.ImplicitPack
import Reference.Validity.ScopeReturn

/-! The ordinary loan supplies its current field tree at release.
For a memory operand the input identifies the original backing and
whether the final Mem is Set. A decoded V carries the value justified
by the byte and address proofs of the instruction. Write access is
required even for a frame place. -/
namespace Reference.Validity.LoanRestore
open ScopeEnd ImplicitPack

variable {V : Type}

-- spec: values.open.borrowed asm.operand.memory
inductive Start (V : Type) where
  | present (v : V)
  | frame | stackElement | stackRange | fullUninitGrant | otherEmpty

-- spec: values.open.borrowed asm.operand.memory
inductive Eligible : Start V → Prop where
  | present : Eligible (.present v)
  | frame : Eligible .frame
  | element : Eligible .stackElement
  | range : Eligible .stackRange
  | cell : Eligible .fullUninitGrant

-- spec: values.open.borrowed asm.operand.memory
def mayLend : Start V → Bool
  | .otherEmpty => false
  | _ => true

-- spec: values.open.borrowed asm.operand.memory
theorem eligible (s : Start V) : mayLend s = true ↔ Eligible s := by
  cases s
  · exact ⟨fun _ => .present, fun _ => rfl⟩
  · exact ⟨fun _ => .frame, fun _ => rfl⟩
  · exact ⟨fun _ => .element, fun _ => rfl⟩
  · exact ⟨fun _ => .range, fun _ => rfl⟩
  · exact ⟨fun _ => .cell, fun _ => rfl⟩
  · exact iff_of_false (by simp [mayLend]) (by intro h; cases h)

-- spec: values.open.borrowed
inductive Loan (V : Type) where
  | ordinary (current : Tree V)
  | memory (start : Start V) (writeRight : Bool) (finalSet : Option V)

-- spec: values.open.borrowed
inductive Released : Loan V → Tree V → Prop where
  | usual : Closes ⟨.borrow,t⟩ (.borrow,out) → Released (.ordinary t) out
  | write : Eligible s → Released (.memory s true (some v)) (.whole .plain v)

-- spec: values.open.borrowed
def release : Loan V → Except Unit (Tree V)
  | .ordinary t => (close ⟨.borrow,t⟩).map Prod.snd
  | .memory s true (some v) => if mayLend s then .ok (.whole .plain v) else .error ()
  | .memory .. => .error ()

-- spec: values.open.borrowed values.open.close
theorem ordinary (t out : Tree V) :
    release (.ordinary t) = .ok out ↔ Closes ⟨.borrow,t⟩ (.borrow,out) := by
  rw [release,← closed]
  unfold close
  dsimp only
  cases pack t <;> simp [Except.map]

-- spec: values.open.borrowed
theorem released (l : Loan V) (out : Tree V) :
    release l = .ok out ↔ Released l out := by
  cases l with
  | ordinary t =>
    rw [ordinary]
    exact ⟨.usual,by intro h; cases h; assumption⟩
  | memory s right v =>
    cases right <;> cases v
    all_goals try exact iff_of_false (by intro h; cases h) (by intro h; cases h)
    rw [release]
    constructor
    · split
      · rename_i yes
        exact fun h => Except.ok.inj h ▸ Released.write ((eligible s).mp yes)
      · intro h; cases h
    · intro h
      cases h with
      | write ok => rw [ite_eq_left ((eligible _).mpr ok)]

-- spec: values.open.borrowed
def stage (V : Type) : Stage (Loan V) (Tree V) Unit :=
  Stage.ofDecision release Released released

-- spec: values.open.borrowed core.check.return
theorem whole {l : Loan V} (ok : Released l out) : ScopeReturn.Whole out := by
  cases ok with
  | usual h =>
    obtain ⟨d,v,eq,_⟩ := restored h
    exact ⟨d,v,congrArg Prod.snd eq⟩
  | write => exact ⟨_,_,rfl⟩

-- spec: values.open.borrowed values.open.close
theorem ordinary_iff (t : Tree V) :
    (∃ out, Released (.ordinary t) out) ↔ ¬ Inside .moved t := by
  rw [← initialized]
  constructor
  · rintro ⟨out,h⟩
    cases h with
    | usual h => obtain ⟨v,h,_⟩ := h; exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨_,.usual ⟨v,h,rfl⟩⟩

-- spec: values.open.borrowed asm.operand.memory
theorem first_store (v : V) :
    release (.memory .frame true (some v)) = .ok (.whole .plain v) ∧
    release (.memory .fullUninitGrant true (some v)) = .ok (.whole .plain v) ∧
    release (.memory .otherEmpty true (some v)) = .error () ∧
    release (.memory .frame false (some v)) = .error () ∧
    release (V := V) (.memory .frame true none) = .error () := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: values.open.borrowed
theorem stolen (b : List V → V) (d : Duty) :
    release (.ordinary (.opened d none b [.moved])) = .error () := by
  cases e : release (.ordinary (.opened d none b [.moved])) with
  | error u => cases u; rfl
  | ok o =>
    have no := (ordinary_iff _).mp ⟨o,(released ..).mp e⟩
    exact False.elim (no (.child (List.mem_cons_self ..) .here))

end Reference.Validity.LoanRestore
