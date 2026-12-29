import Reference.Validity.AddressUse
import Reference.Validity.PointerCases

/-! Address projections of the chapter 149 and 158 fixtures. A register
observation is a word. Returning a pointer requires the named snapshot
and a supplied proof about that word. -/
namespace Reference.Validity.AddressWitness
open PointerSpace AddressUse PointerCases

variable {w : Placement}

-- spec: mem.addr asm.mem.wrap
theorem same_elements (l m : Loc) (same : l = m) (i size : Nat) :
    addr w (elem l size i) = addr w (elem m size i) := by rw [same]

-- spec: mem.addr asm.mem.wrap
theorem far (l : Loc) :
    addr w (elem l 8 2305843009213693952) = addr w l := by
  apply Fin.ext
  rw [element,show 2305843009213693952 * 8 = 2^64 by decide,
    Nat.add_mod_right,Nat.mod_eq_of_lt (addr w l).isLt]

-- spec: mem.addr
theorem optional (p : Option (Ptr w)) :
    resolve .input (.nullable p) = .ok (.inl (bits p)) ∧
    (bits p = 0 ↔ p = none) := ⟨rfl,(nullable w p).1⟩

-- spec: mem.addr
theorem first (p : Ptr w) (read : Word → Word) :
    ∃ a : Word, resolve .input (.pointer p) = .ok (.inl a) ∧
      read a + 1 = read (addr w p.val) + 1 :=
  ⟨_,rfl,rfl⟩

-- spec: mem.addr mem.model core.rval.ptr
inductive Evidence (w : Placement) (t : Word) where
  | missing
  | named (q : Option (Ptr w)) (proof : t = bits q)

-- spec: mem.addr mem.model core.rval.ptr
def recover {t : Word} : Evidence w t → Except Unit (Option (Ptr w))
  | .missing => .error ()
  | .named q _ => .ok q

-- spec: mem.addr mem.model core.rval.ptr
theorem recovered {t : Word} (e : Evidence w t) (q : Option (Ptr w)) :
    recover e = .ok q ↔ ∃ h : t = bits q, e = .named q h := by
  cases e with
  | missing =>
    exact iff_of_false (fun h => nomatch h) (by rintro ⟨_,h⟩; contradiction)
  | named r h =>
    constructor
    · intro ok
      obtain rfl := Except.ok.inj ok
      exact ⟨h,rfl⟩
    · rintro ⟨_,eq⟩; cases eq; rfl

-- spec: mem.addr mem.model core.rval.ptr
def stage (w : Placement) (t : Word) : Stage (Evidence w t) (Option (Ptr w)) Unit :=
  Stage.ofDecision recover (fun e q => ∃ h : t = bits q, e = .named q h) recovered

-- spec: mem.addr mem.model core.rval.ptr
theorem unnamed (w : Placement) (t : Word) :
    (stage w t).check .missing = .error () := rfl

-- spec: mem.addr core.rval.ptr
theorem other (p q : Ptr w) (same : addr w p.val = addr w q.val) :
    (stage w (addr w p.val)).check (.named (some q) same) = .ok (some q) := rfl

-- spec: mem.addr core.rval.ptr gen.std.pointer
theorem not_loaded :
    let p := cell 1 5
    let q := cell 2 6
    (stage reused (addr reused p.val)).check (.named (some q) rfl) = .ok (some q) ∧
    p ≠ q := ⟨rfl,by decide⟩

end Reference.Validity.AddressWitness
