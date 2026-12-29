import Reference.Validity.GrantSource
import Reference.Validity.SealLayout

/-! A library definition records how its share authority is obtained. Direct use, a sealed wrapper and an abstract view need not have the same layout. Combining definitions records every charter in order, including repeated carrier types. Ordinary data and unrelated resources are outside this projection. -/
namespace Reference.Validity.GrantLibrary
open StakeAsset GrantSource

-- spec: perm.define
inductive Definition where
  | use (s : Source)
  | wrapper (d : SealLayout.Declaration) (underlying : Definition)
  | view (id : Nat) (underlying : Definition)
  | both (left right : Definition)

variable (e : Classes)

-- spec: perm.define
inductive Valid : Definition → List Nat → Prop where
  | direct : Eligible e c → Valid (.use (.share c)) [c]
  | wrapped : SealLayout.Valid d d.layout → Valid p ks → Valid (.wrapper d p) ks
  | viewed {id : Nat} : Valid p ks → Valid (.view id p) ks
  | joined : Valid a xs → Valid b ys → Valid (.both a b) (xs ++ ys)

-- spec: perm.define
def collect : Definition → Except Unit (List Nat)
  | .use s => do
    let .share c ← select e s | .error ()
    .ok [c]
  | .wrapper d p => do
    let _ ← SealLayout.check d
    collect p
  | .view _ p => collect p
  | .both a b => do
    let xs ← collect a
    let ys ← collect b
    .ok (xs ++ ys)

-- spec: perm.define perm.struct
theorem collected (d : Definition) (cs : List Nat) :
    collect e d = .ok cs ↔ Valid e d cs := by
  constructor
  · induction d generalizing cs with
    | use s =>
      rw [collect,bind_ok]
      rintro ⟨a,v,h⟩
      cases (selected ..).mp v with
      | root => cases h
      | share ok => cases h; exact .direct ok
    | wrapper d p ih =>
      rw [collect,bind_ok]
      rintro ⟨layout,h,rest⟩
      obtain ⟨form,sealedOk,_⟩ := (SealLayout.checked ..).mp h
      exact .wrapped ⟨form,sealedOk,rfl⟩ (ih _ rest)
    | view _ _ ih => exact fun h => .viewed (ih _ h)
    | both _ _ ih jh =>
      simp only [collect,bind_ok,Except.ok.injEq]
      rintro ⟨_,l,_,r,rfl⟩
      exact .joined (ih _ l) (jh _ r)
  · intro ok
    induction ok with
    | direct p =>
      rw [collect,bind_ok]
      exact ⟨_,(selected ..).mpr (.share p),rfl⟩
    | wrapped sealedOk _ ih =>
      rw [collect,bind_ok]
      exact ⟨_,(SealLayout.checked ..).mpr sealedOk,ih⟩
    | viewed _ ih => exact ih
    | joined _ _ ih jh =>
      rw [collect,bind_ok]
      exact ⟨_,ih,(bind_ok ..).mpr ⟨_,jh,rfl⟩⟩

-- spec: perm.define
def stage := Stage.ofDecision (collect e) (Valid e) (collected e)

-- spec: perm.define
def bases : Definition → List Source
  | .use s => [s]
  | .wrapper _ p | .view _ p => bases p
  | .both a b => bases a ++ bases b

-- spec: perm.define perm.deed perm.charter
theorem backing (ok : Valid e d ks) :
    ks ≠ [] ∧ bases d = ks.map Source.share ∧ ∀ k ∈ ks, Eligible e k := by
  induction ok with
  | direct p => simp [bases,p]
  | wrapped _ _ ih | viewed _ ih => exact ih
  | joined _ _ ih jh =>
    have nonempty := ih.1
    refine ⟨by simp [nonempty],by simp [bases,ih.2.1,jh.2.1],?_⟩
    intro k m
    exact (List.mem_append.mp m).elim (ih.2.2 _) (jh.2.2 _)

-- spec: perm.define perm.root
theorem root (k : RootKind.Kind) (p : Definition)
    (appears : Source.root (.resolved k) ∈ bases p) : (stage e).check p = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  rw [(backing e h).2.1] at appears
  simp at appears

-- spec: perm.define
theorem direct (k : Nat) :
    (stage e).check (.use (.share k)) = .ok [k] ↔ Eligible e k := by
  rw [Stage.accepts]
  exact ⟨fun h => (backing e h).2.2 k (.head _),Valid.direct⟩

-- spec: perm.define perm.struct
theorem wrapper (d : SealLayout.Declaration) (p : Definition) (ks : List Nat) :
    (stage e).check (.wrapper d p) = .ok ks ↔
      SealLayout.Valid d d.layout ∧ (stage e).check p = .ok ks := by
  rw [Stage.accepts,Stage.accepts]
  constructor
  · intro h; cases h with | wrapped ok rest => exact ⟨ok,rest⟩
  · exact fun ⟨ok,rest⟩ => .wrapped ok rest

end Reference.Validity.GrantLibrary
