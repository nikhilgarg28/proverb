import Reference.Validity.GrantFamily

/-! The support of an owned permission value. Select each backing occurrence once by position. Equal stake values at different positions are allowed. A shared borrow can observe the same support repeatedly without packing it again. Rules for an abstract library view constrain when that support is exposed. -/
namespace Reference.Validity.GrantBundle
open GrantShare (Slot)
open GrantFamily
variable {R : Nat → Type} (w : World R)

-- spec: perm.define
structure Request where
  definition : GrantLibrary.Definition
  positions : List Slot

-- spec: perm.define
def types (ps : List Slot) : List Nat := ps.map fun p => p.asset.carrier

-- spec: perm.define
def Valid (q : Request) (vs : List (Value R)) :=
  GrantLibrary.Valid w.classes q.definition (types q.positions) ∧
    q.positions.Nodup ∧ Each (Owns w) q.positions vs

-- spec: perm.define
def pack (q : Request) : Except Unit (List (Value R)) := do
  let cs ← GrantLibrary.collect w.classes q.definition
  if cs = types q.positions ∧ q.positions.Nodup then q.positions.mapM (read w)
  else .error ()

-- spec: perm.define
theorem packed (q : Request) (vs : List (Value R)) : pack w q = .ok vs ↔ Valid w q vs := by
  have part := traverse (read w) (Owns w) q.positions (fun x _ => fetched w x) vs
  simp only [pack,bind_ok,GrantLibrary.collected,guard_success,part,Valid]
  exact ⟨fun ⟨_,ok,⟨eq,h⟩,e⟩ => ⟨eq ▸ ok,h,e⟩,fun ⟨ok,h,e⟩ => ⟨_,ok,⟨rfl,h⟩,e⟩⟩

-- spec: perm.define
def stage := Stage.ofDecision (pack w) (Valid w) (packed w)

-- spec: perm.define perm.deed
theorem lineage (ok : Valid w q vs) :
    vs ≠ [] ∧ GrantLibrary.bases q.definition =
      vs.map (fun v => GrantSource.Source.share v.key.carrier) := by
  have keys : ∀ (ps : List Slot) (xs : List (Value R)), Each (Owns w) ps xs →
      types ps = xs.map (fun v => v.key.carrier) := by
    intro ps xs aligned
    induction aligned with
    | nil => rfl
    | cons a _ ih =>
      rw [show ∀ p ps, types (p :: ps) = p.asset.carrier :: types ps from fun _ _ => rfl,
        List.map_cons,(indexed w a).1,ih]
  have back := GrantLibrary.backing w.classes ok.1
  have matchKeys := keys _ _ ok.2.2
  constructor
  · intro h
    rw [h,List.map_nil] at matchKeys
    exact back.1 matchKeys
  · rw [back.2.1,matchKeys,List.map_map]
    rfl

-- spec: perm.define perm.deed perm.invariant
theorem all_live (h : Sound w) (ok : Valid w q vs) (v : Value R) (present : v ∈ vs) :
    ∃ p ∈ q.positions, p ∈ w.held ∧ p.asset = v.key ∧
       v.key.name < (w.stores v.key.carrier).next ∧
       ((w.stores v.key.carrier).pool v.key.name)[p.position]? = some v.stake := by
  suffices ∀ ps vs, Each (Owns w) ps vs → v ∈ vs → ∃ p ∈ ps, Owns w p v by
    obtain ⟨p,m,a⟩ := this _ _ ok.2.2 present
    exact ⟨p,m,(indexed w a).2.1,(indexed w a).1,live w h p v a⟩
  intro ps xs alignment
  induction alignment with
  | nil => intro m; cases m
  | cons a _ ih =>
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.head _,a⟩
    · obtain ⟨p,mem,val⟩ := ih m
      exact ⟨p,.tail _ mem,val⟩

-- spec: perm.define perm.deed
theorem repeated (q : Request) (bad : ¬q.positions.Nodup) :
    (stage w).check q = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,_,h,_⟩ => bad h

-- spec: perm.define perm.deed
theorem pair (p q : Slot) (a b : Value R) (ha : Owns w p a) (hb : Owns w q b) :
    let d := GrantLibrary.Definition.both (.use (.share p.asset.carrier))
      (.use (.share q.asset.carrier))
    (stage w).check ⟨d,[p,q]⟩ = .ok [a,b] ↔ p ≠ q := by
  intro d
  rw [Stage.accepts]
  constructor
  · intro ok
    exact (List.nodup_cons.mp ok.2.1).1 ∘ List.mem_singleton.mpr
  · intro ne
    have leaf {p : Slot} {v : Value R} (a : Owns w p v) :
        StakeAsset.Eligible w.classes p.asset.carrier := (indexed w a).1.symm ▸ (indexed w a).2.2
    exact ⟨.joined (.direct (leaf ha)) (.direct (leaf hb)),by simp [ne],.cons ha (.cons hb .nil)⟩

end Reference.Validity.GrantBundle
