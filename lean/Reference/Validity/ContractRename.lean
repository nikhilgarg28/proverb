import Reference.Validity.ContractSyntax

namespace Reference.Validity.ContractRename
open ContractAlign ContractNames ContractSyntax

-- spec: gen.trait.contract
def written (f : Nat → Nat) : Written → Written
  | .part t => .part (rename f t)
  | .app a b => .app (written f a) (written f b)
  | .opening s a => .opening s (written f a)

-- spec: gen.trait.contract
def change (f : Nat → Nat) (s : Schema) : Schema :=
  {s with
    names := s.names.map f
    modes := s.modes.map (rename f)
    binders := s.binders.map (rename f)
    bounds := s.bounds.map (rename f)
    fields := s.fields.map fun x => {x with term := written f x.term}}

-- spec: gen.trait.contract
theorem unique (f : Nat → Nat) (ok : Faithful f) (ns : List Nat) :
    (ns.map f).Nodup ↔ ns.Nodup := by
  induction ns with
  | nil => simp
  | cons n rest ih =>
    have mem : f n ∈ rest.map f ↔ n ∈ rest := by
      rw [List.mem_map]
      exact ⟨fun ⟨m,h,eq⟩ => ok m n eq ▸ h,fun h => ⟨n,h,rfl⟩⟩
    simp only [List.map_cons,List.nodup_cons,mem,ih]

-- spec: gen.trait.contract
theorem at_field (c : Context) (ns : List Nat) (f : Nat → Nat) (ok : Faithful f) (t : Written) :
    read c (ns.map f) (written f t) = read c ns t := by
  induction t with
  | part => simp only [ContractSyntax.read,written,consistent c ns _ f ok]
  | app _ _ ih jh => simp only [ContractSyntax.read,written,ih,jh]
  | opening _ _ ih => simp only [ContractSyntax.read,written,ih]

-- spec: gen.trait.contract
theorem unchanged (c : Context) (s : Schema) (f : Nat → Nat) (ok : Faithful f) :
    prepare c (change f s) = prepare c s := by
  have terms : lower c (s.names.map f) ∘ rename f = lower c s.names :=
    funext fun t => consistent c s.names t f ok
  have fields : field c (s.names.map f) ∘ (fun x : Field => {x with term := written f x.term})
      = field c s.names := by
    funext x
    simp only [Function.comp_apply,field,at_field c s.names f ok]
  simp only [prepare,change,List.mapM_map,terms,fields,unique f ok]

-- spec: gen.trait.contract
theorem independent (c : Context) (s t : Schema) (f g : Nat → Nat)
    (hf : Faithful f) (hg : Faithful g) :
    (prepare c (change f s),prepare c (change g t)) = (prepare c s,prepare c t) := by
  rw [unchanged c s f hf,unchanged c t g hg]

end Reference.Validity.ContractRename
