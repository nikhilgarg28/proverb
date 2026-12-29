import Reference.Validity.JoinSignature

/-! Instantiate the very same list of slots at each source jump.
Before emission the edge carries a store, state of opened places and
ordinary argument checking context. There are no preselected Core
arguments in the input. -/
namespace Reference.Validity.JoinSend
open JoinOrigin JoinParameter JoinSignature JoinFrame JoinState JoinRows
open JoinJump JoinArguments VersionPath

-- spec: elab.join
structure Site (S : Type) where
  store : Store
  opened : Nat → Option (List ArrivalShape.Shape)
  context : S
  values : Values

-- spec: elab.join
structure Setup where
  source : Context
  locals : List Local
  layout : JoinHead.Layout
  before : Store
  names : List Place → Names

variable {S : Type}

-- spec: elab.join
def decl (d : Setup) (p : Plan) : JoinChecked.Decl :=
  ⟨d.layout,⟨d.before,d.source.places⟩,d.locals,
    ⟨p.places,(fields p.columns).map (parameter d.source.bindings p.columns (d.names p.places))⟩⟩

-- spec: elab.join
def edge (slots : List Slot) (s : Site S) : Edge S :=
  ⟨⟨s.store,slots.map (supply s.values),s.context⟩,s.opened⟩

-- spec: elab.join
def jumps (slots : List Slot) (xs : List (Arm (Site S))) :=
  (arriving xs).map fun a => edge slots a.site

-- spec: elab.join
theorem from_arm (slots : List Slot) (xs : List (Arm (Site S))) (e : Edge S) :
    e ∈ jumps slots xs ↔ ∃ a ∈ xs, JoinFactMerge.Arrives a.exit ∧ edge slots a.site = e := by
  simp only [jumps,List.mem_map,arrival,and_assoc]

-- spec: elab.join core.check.join
theorem shapes (xs : List (Arm (Site S))) (slots : List Slot) (k : Nat) :
    (jumps slots xs).map (atHome k) = (jumps [] xs).map (atHome k) := by
  rw [jumps,jumps,List.map_map,List.map_map]; rfl

-- spec: elab.join core.check.join
theorem rows (d : Setup) (xs : List (Arm (Site S))) (slots : List Slot)
    (rs : List Row) :
    Each (Class .ordinary (jumps slots xs)) d.locals rs ↔
      Each (Class .ordinary (jumps [] xs)) d.locals rs := by
  have same : Class .ordinary (jumps slots xs) = Class .ordinary (jumps [] xs) := by
    funext x r; rw [Class,Class,shapes xs slots]
  rw [same]

-- spec: elab.join core.check.join
theorem at_slot (d : Setup) (p : Plan) (s : Site S) {i : Nat}
    (m : (fields p.columns)[i]? = some w) :
    (decl d p).sig.parameters[i]? =
      some (parameter d.source.bindings p.columns (d.names p.places) w) ∧
    (edge (fields p.columns) s).jump.args[i]? = some (supply s.values w) := by
  simp only [decl,edge,List.getElem?_map,m,Option.map_some,and_self]

-- spec: elab.join core.check.join
theorem witness (d : Setup) (p : Plan) (xs : List (Arm (Site S))) (check : Checker S)
    (ok : JoinChecked.Valid check .ordinary (decl d p) (jumps (fields p.columns) xs) out)
    (a : Arm (Site S)) (m : a ∈ xs) (live : JoinFactMerge.Arrives a.exit)
    {i : Nat} (slot : (fields p.columns)[i]? = some w) :
    ∃ vs ty l r, Current a.site.store p.places vs ∧
      JoinSubstitute.Reads ⟨vs,((fields p.columns).map (supply a.site.values)).take i⟩
        (parameter d.source.bindings p.columns (d.names p.places) w) ty ∧
      (check ty (supply a.site.values w)).valid l r := by
  have mem := (from_arm (fields p.columns) xs _).mpr ⟨a,m,live,rfl⟩
  obtain ⟨param,arg⟩ := at_slot d p a.site slot
  obtain ⟨vs,ty,x,l,r,now,t,h,g⟩ := JoinChecked.required check _ _ ok mem param
  rw [arg] at t
  cases t
  exact ⟨vs,ty,l,r,now,h,g⟩

end Reference.Validity.JoinSend
