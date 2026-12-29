import Reference.Validity.ContractNames

/-! The positions of parameters, needs and results are those assigned
by declaration formation. The binder vector lists their resolved
names and the generic binders in the corresponding order. Explicit
openings remain syntax until checking in the signature's own scope. -/
namespace Reference.Validity.ContractSyntax
open ContractAlign ContractNames OverrideContract

-- spec: gen.trait.contract gen.trait.contract.restate
inductive Written where
  | part (term : Term)
  | app (fn arg : Written)
  | opening (site : SignatureCall.Site) (call : Written)

-- spec: gen.trait.contract gen.trait.contract.restate
def read (c : Context) (ns : List Nat) : Written → Except Unit SignatureTree.Term
  | .part t => SignatureTree.Term.plain <$> lower c ns t
  | .app f x => read c ns f >>= fun a => SignatureTree.Term.app a <$> read c ns x
  | .opening s t => SignatureTree.Term.opening s <$> read c ns t

-- spec: gen.trait.contract gen.trait.contract.restate
inductive Reads (c : Context) (ns : List Nat) : Written → SignatureTree.Term → Prop where
  | part : Aligned c ns t e → Reads c ns (.part t) (.plain e)
  | app : Reads c ns f a → Reads c ns x b → Reads c ns (.app f x) (.app a b)
  | opening : Reads c ns t e → Reads c ns (.opening s t) (.opening s e)

-- spec: gen.trait.contract gen.trait.contract.restate
theorem reads (c : Context) (ns : List Nat) (t : Written) (out : SignatureTree.Term) :
    read c ns t = .ok out ↔ Reads c ns t out := by
  constructor
  · induction t generalizing out with
    | part t =>
      simp only [read,map_ok,aligned]
      rintro ⟨_,h,rfl⟩; exact .part h
    | app _ _ ih jh =>
      simp only [read,bind_ok,map_ok]
      rintro ⟨_,a,_,b,rfl⟩; exact .app (ih _ a) (jh _ b)
    | opening _ _ ih =>
      rw [read,map_ok]
      rintro ⟨_,h,rfl⟩; exact .opening (ih _ h)
  · intro h
    induction h with
    | part h => rw [read,(aligned ..).mpr h]; rfl
    | app _ _ ih jh => rw [read,ih,jh]; rfl
    | opening _ ih => rw [read,ih]; rfl

-- spec: gen.trait.contract
structure Field where
  position : SignatureCall.Position
  term : Written

-- spec: gen.trait.contract
structure Schema where
  kind : Kind
  names : List Nat
  modes : List Term
  binders : List Term
  bounds : List Term
  fields : List Field

-- spec: gen.trait.contract
structure Prepared where
  header : Header
  fields : List SignatureEntry.Field

-- spec: gen.trait.contract
def field (c : Context) (ns : List Nat) (x : Field) :=
  SignatureEntry.Field.mk x.position <$> read c ns x.term

-- spec: gen.trait.contract
def Related (c : Context) (ns : List Nat) (x : Field) (y : SignatureEntry.Field) :=
  x.position = y.position ∧ Reads c ns x.term y.term

-- spec: gen.trait.contract
theorem positioned (c : Context) (ns : List Nat) (x : Field) (y : SignatureEntry.Field) :
    field c ns x = .ok y ↔ Related c ns x y := by
  cases y
  simp [field,map_ok,reads,Related]
  exact and_comm

-- spec: gen.trait.contract
def prepare (c : Context) (s : Schema) : Except Unit Prepared :=
  if s.names.Nodup then
    s.modes.mapM (lower c s.names) >>= fun ms =>
    s.binders.mapM (lower c s.names) >>= fun bs =>
    s.bounds.mapM (lower c s.names) >>= fun qs =>
    Prepared.mk ⟨s.kind,ms,bs,qs⟩ <$> s.fields.mapM (field c s.names)
  else .error ()

-- spec: gen.trait.contract
def Valid (c : Context) (s : Schema) (t : Prepared) :=
  s.names.Nodup ∧ s.kind = t.header.kind ∧
  Each (Aligned c s.names) s.modes t.header.modes ∧
  Each (Aligned c s.names) s.binders t.header.binders ∧
  Each (Aligned c s.names) s.bounds t.header.bounds ∧
  Each (Related c s.names) s.fields t.fields

-- spec: gen.trait.contract
theorem prepared (c : Context) (s : Schema) (t : Prepared) :
    prepare c s = .ok t ↔ Valid c s t := by
  have terms := fun xs ys => traverse (lower c s.names) (Aligned c s.names) xs
    (fun x _ => aligned c s.names x) ys
  have fields := fun ys => traverse (field c s.names) (Related c s.names) s.fields
    (fun x _ => positioned c s.names x) ys
  rcases t with ⟨⟨k,ms,bs,qs⟩,fs⟩
  simp only [prepare,guard_success,bind_ok,map_ok,terms,fields,Valid,Prepared.mk.injEq,Header.mk.injEq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,a,_,b,_,d,_,f,⟨rfl,rfl,rfl,rfl⟩,rfl⟩; exact ⟨rfl,a,b,d,f⟩
  · rintro ⟨rfl,a,b,d,f⟩; exact ⟨_,a,_,b,_,d,_,f,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

-- spec: gen.trait.contract
def stage (c : Context) : Stage Schema Prepared Unit :=
  Stage.ofDecision (prepare c) (Valid c) (prepared c)

end Reference.Validity.ContractSyntax
