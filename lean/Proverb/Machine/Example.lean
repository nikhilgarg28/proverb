/-
The first worked proof of RFC 0082's plan (step 1a): replacing a heap
value that holds a Grant, then running the old value's destructor.

The values are bytes and `Holder`s. A `Holder` is a byte plus a whole
`Grant<u8, b, 1>` for another cell and that cell's block token, like a
`Box<u8>` inside a struct. Its grant and token have no bytes: they are its
logical part.

Cell `A` holds `Holder { inner: B (holding 7), x: 1 }`. The program owns
the whole Grant for `A` and a new `Holder { inner: C (holding 8), x: 2 }`.
It assigns the new value to `*A` (`mach.assign`: replace, then drop):

  1. `replace` through `via_mut`: the new value's grant for `C` moves into
     memory, the old value's grant for `B` comes out to the program;
  2. the old value's destructor takes `B`'s value (7) out of `B`,
  3. turns the empty cell and its token back into the fresh block,
  4. and retires the block (`free`).

No step faults and the global invariant holds after each one.
-/
import Proverb.Machine.Adoption
import Proverb.Machine.HeapOps

namespace Proverb.Machine
open Charter Classical

noncomputable section

inductive ETy where
  | byte
  | holder
  deriving DecidableEq

inductive EV where
  | byte (b : UInt8)
  /-- A byte, and a whole Grant for the cell `inner` with slot `slot`,
      with that cell's block token. -/
  | holder (inner : Nat) (slot : Option EV) (x : UInt8)

inductive EG where
  | none
  | grant (inner : Nat) (slot : Option EV)

def EV.decode : ETy → List AByte → EG → Option EV
  | .byte, [.data b], .none => some (.byte b)
  | .holder, [.data x], .grant i s => some (.holder i s x)
  | _, _, _ => none

def EVs : Values where
  Ty := ETy
  V := EV
  G := EG
  size _ := 1
  align _ := 1
  hasTy v t := match v, t with
    | .byte _, .byte => True
    | .holder _ _ _, .holder => True
    | _, _ => False
  encode v := match v with
    | .byte b => [.data b]
    | .holder _ _ x => [.data x]
  ghost v := match v with
    | .byte _ => .none
    | .holder i s _ => .grant i s
  decode := EV.decode
  copyable g := g = .none
  plain t := match t with
    | .byte => some .none
    | .holder => none
  plain_copyable t g h := by cases t <;> simp_all
  align_pos _ := by decide
  align_dvd_size _ := by decide
  encode_len v t h := by cases v <;> cases t <;> simp_all
  roundtrip v t h := by cases v <;> cases t <;> simp_all [EV.decode]
  decode_ty t bs g v h := by
    unfold EV.decode at h
    split at h <;> simp_all <;> (cases h; trivial)
  decode_ghost t bs g v h := by
    unfold EV.decode at h
    split at h <;> simp_all <;> (cases h; rfl)

/-- Every Corp of this setting keeps cells; the Heap is tag 0. -/
abbrev ER : Nat → Type := fun _ => HStake EVs

/-- What a `Holder`'s grant and token hold: the cell and its block. -/
def holderStake (i : Nat) (s : Option EV) : HStake EVs :=
  join (cellS (Vs := EVs) ETy.byte (cellLoc i) PFrac.one s) (tokS i 1 1)

noncomputable def EP : HeapParams EVs ER where
  gst g := match g with
    | .none => empty
    | .grant i s => Holding.single 0 (holderStake i s)
  gst_copy g h := by subst h; rfl
  Cs := heapCorpSucc

abbrev ES : Setting := heapSetting EP

/-! ### Holdings -/

theorem single_join (c : Nat) (x y : ES.F.S c) :
    Holding.single (F := ES.F) c (join x y) = join (Holding.single c x) (Holding.single c y) := by
  funext d
  by_cases e : c = d
  · subst e; simp
  · simp [Holding.single_ne _ e, unit]

theorem single0_join (x y : HStake EVs) :
    Holding.single (F := ES.F) 0 (join x y) =
      join (Holding.single (F := ES.F) 0 x) (Holding.single (F := ES.F) 0 y) :=
  single_join 0 x y

theorem single_empty (c : Nat) : Holding.single (F := ES.F) c empty = empty := by
  funext d; by_cases e : c = d
  · subst e; simp
  · simp [Holding.single_ne _ e]

/-- The world respects equal holdings. -/
theorem inv_own {m : Mem ES.Vs} {o o' : Holding ES.F} (e : o = o') (h : Inv ES ⟨m, o⟩) :
    Inv ES ⟨m, o'⟩ := e ▸ h

/-! ### The worked proof -/

/-- The old and new contents of `A`. -/
def oldA (iB : Nat) : EV := .holder iB (some (.byte 7)) 1
def newA (iC : Nat) : EV := .holder iC (some (.byte 8)) 2

/-- What the program owns for the whole cell `A` with slot `s`. -/
def grantA (a : Loc) (s : Option EV) : Holding ES.F :=
  (grantPlaceMut EP ETy.holder a).stakes s

theorem replace_then_drop {w : World ES} (hw : Inv ES w) (a : Loc) (iB iC : Nat)
    (o : Holding ES.F)
    (ho : w.own = join (grantA a (some (oldA iB))) (join (ES.gst (ES.Vs.ghost (newA iC))) o)) :
    -- 1. the replace can run
    (∃ m2, Replace w.mem ETy.holder a (newA iC) (oldA iB) m2) ∧
    ∀ old m2, Replace w.mem ETy.holder a (newA iC) old m2 →
      -- it returned the old value, and the invariant holds
      old = oldA iB ∧
      Inv ES ⟨m2, join (grantA a (some (newA iC))) (join (Holding.single 0 (holderStake iB
        (some (.byte 7)))) o)⟩ ∧
      -- 2. the destructor's `take` from `B` does not fault, and returns 7
      ¬ Faults m2 (.take ETy.byte (cellLoc iB)) ∧
      ∀ r m3, Step m2 (.take ETy.byte (cellLoc iB)) r m3 →
        r = .val (.byte 7) ∧
        -- 3. (`free`'s exchange, no memory step) and 4. its retire does
        -- not fault, and the invariant holds with only the new value's
        -- cell owned
        ¬ Faults m3 (.retire 0 iB) ∧
        ∀ r' m4, Step m3 (.retire 0 iB) r' m4 →
          Inv ES ⟨m4, join (grantA a (some (newA iC))) o⟩ := by
  -- A holder snapshot excludes the byte-only variant by construction.
  let repr := fun x : Nat × UInt8 × UInt8 => EV.holder x.1 (some (.byte x.2.1)) x.2.2
  let slot := typedGrant EP ETy.holder a repr (fun _ => trivial)
  obtain ⟨ex, ok⟩ := via_write_typed hw slot (iB, 7, 1) (iC, 8, 2) rfl o ho
  refine ⟨ex, fun old m2 r => ?_⟩
  obtain ⟨eold, inv2, _⟩ := ok old m2 r
  have eold' : old = oldA iB := eold
  subst eold'
  refine ⟨rfl, inv2, ?_⟩
  -- the program now owns the old value's grant for `B` and its token
  let o2 : Holding ES.F := join (grantA a (some (newA iC))) (join (Holding.single 0
    (tokS (Vs := EVs) iB 1 1)) o)
  have own2 : join (grantA a (some (newA iC))) (join (Holding.single 0 (holderStake iB
      (some (.byte 7)))) o) =
      join (Holding.single 0 (cellS (Vs := EVs) ETy.byte (cellLoc iB) PFrac.one (some (.byte 7))))
        (join (moveIn ES (.take ETy.byte (cellLoc iB))) o2) := by
    simp only [holderStake, moveIn, o2]
    erw [single_join 0]
    rw [unit_left]; ac_rfl
  have inv2' := inv_own own2 inv2
  have T := take_triple EP ETy.byte (cellLoc iB) (.byte 7)
  obtain ⟨nf, ok3⟩ := triple_step inv2' T rfl
  -- what `B` holds, read through the program's grant for it
  have rd : observe m2 ETy.byte (cellLoc iB) = some (.byte 7) := by
    have own2b : join (grantA a (some (newA iC))) (join (Holding.single 0 (holderStake iB
        (some (.byte 7)))) o) =
        join ((grantPlace EP ETy.byte (cellLoc iB) PFrac.one).stakes (some (.byte 7)))
          (join (grantA a (some (newA iC))) (join (Holding.single 0 (tokS (Vs := EVs) iB 1 1)) o)) := by
      simp only [holderStake, grantPlace]
      erw [single_join 0]; ac_rfl
    exact via_read (inv_own own2b inv2) (grantPlace EP ETy.byte (cellLoc iB) PFrac.one)
      (s := some (.byte 7)) rfl rfl
  refine ⟨nf, fun r m3 s3 => ⟨take_reply s3 rd, ?_⟩⟩
  have r7 := take_reply s3 rd
  subst r7
  have inv3 := ok3 _ m3 s3
  -- 3. `free`'s exchange: the empty cell and its token become the fresh block
  have own3 : join (Holding.single 0 (cellS (Vs := EVs) ETy.byte (cellLoc iB) PFrac.one none))
      (join (moveOut ES (.take ETy.byte (cellLoc iB)) (.val (.byte 7))) o2) =
      join (Holding.single 0 (join (cellS (Vs := EVs) ETy.byte (cellLoc iB) PFrac.one none)
        (tokS (Vs := EVs) iB 1 1))) (join (grantA a (some (newA iC))) o) := by
    have : moveOut ES (.take ETy.byte (cellLoc iB)) (.val (.byte 7)) = empty := rfl
    simp only [this, o2]
    erw [single_join 0]
    rw [unit_left]; ac_rfl
  have inv3' := exchange_step (c := 0) (inv_own own3 inv3) rfl
    (y := hborn (Vs := EVs) ⟨iB, 0⟩ 1 1)
    (fun v rest h => uncarve (Vs := EVs) ETy.byte iB 1 1 v rest h)
  -- 4. the retire takes the whole `born` stake back
  have rs := retire_step (c := 0) (i := iB) (n := 1) (al := 1) inv3'
    (fun v rest h => Adoption.heap_clean_on_return v rest h) rfl
  exact ⟨rs.1, fun r' m4 s4 => rs.2 r' m4 s4⟩

end

end Proverb.Machine
