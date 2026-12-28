import Reference.Validity.BundleCall

/-! Placement on one resolved control-flow path. The first statement in the use spine is the innermost consumer. A binding to an alias extends the hold to that block. Ordinary values are bound at the call and are independent of its eventual release. -/
namespace Reference.Validity.BundleLower
open BundleCall BundleExtent BundleExit YieldColumns

-- spec: elab.accessor-extent values.alias.tuple
structure Site where
  inner : Nat
  outer : List Nat
  aliasBlock : Option Nat

-- spec: elab.accessor-extent values.alias.tuple
def owner (atUse : Site) : Scope :=
  match atUse.aliasBlock with
  | none => .statement atUse.inner
  | some b => .block b

-- spec: elab.accessor-extent values.alias.tuple
inductive Op where
  | acquire (key : Nat)
  | own (name : Nat)
  | event (e : Event)
  | release (key : Nat)
  | publish (key : Nat)
  | pass (key : Nat)

variable {V : Type} (g : Group V)

-- spec: elab.accessor-extent values.alias.tuple
def prelude (key : Nat) (ps : List Piece) :=
  Op.acquire key :: (ps.filterMap YieldColumns.own).map Op.own

-- spec: elab.accessor-extent values.alias.tuple
def atEnd (key : Nat) : Effect V → List Op
  | .live _ => []
  | .passed _ => [.pass key]
  | .ended .. => [.release key,.publish key]

-- spec: elab.accessor-extent values.alias.tuple
def emitExit (last : List Op) : Option Event → List Op
  | none => []
  | some (.endOf (.statement i)) => .event (.endOf (.statement i)) :: last
  | some e => last ++ [.event e]

-- spec: elab.accessor-extent values.alias.tuple
def body (key : Nat) (q : Span) (r : Effect V) :=
  q.live.map Op.event ++ emitExit (atEnd key r) q.boundary ++ q.rest.map Op.event

-- spec: elab.accessor-extent values.alias.tuple
structure Output (V : Type) where
  code : List Op
  values : List Nat
  result : Effect V

variable (atUse : Site) (ps : List Piece)

-- spec: elab.accessor-extent values.alias.tuple
def assemble (q : Span) (r : Effect V) : Output V :=
  ⟨prelude g.key ps ++ body g.key q r,ps.filterMap YieldColumns.own,r⟩

-- spec: elab.accessor-extent values.alias.tuple
def lower (es : List Event) : Except Unit (Output V) :=
  let p := schedule g.key (owner atUse) es
  assemble g ps p.span <$> close g p.outcome

-- spec: elab.accessor-extent values.alias.tuple
def Emits (es : List Event) (o : Output V) :=
  ∃ p r, Correct g.key (owner atUse) es p ∧ Settles g p.outcome r ∧
    assemble g ps p.span r = o

-- spec: elab.accessor-extent values.alias.tuple
theorem lowered (es : List Event) (o : Output V) :
    lower g atUse ps es = .ok o ↔ Emits g atUse ps es o := by
  simp only [lower,map_ok,closed,Emits,← planned]
  constructor
  · rintro ⟨_,h,rfl⟩; exact ⟨_,_,rfl,h,rfl⟩
  · rintro ⟨_,_,rfl,h,rfl⟩; exact ⟨_,h,rfl⟩

-- spec: elab.accessor-extent values.alias.tuple
def stage := Stage.ofDecision (lower g atUse ps) (Emits g atUse ps) (lowered g atUse ps)

-- spec: elab.accessor-extent values.alias.tuple
theorem owned_first (ok : (stage g atUse ps).check es = .ok out) :
    out.values = ps.filterMap YieldColumns.own ∧
    ∃ tail, out.code = Op.acquire g.key :: out.values.map Op.own ++ tail := by
  obtain ⟨_,_,_,_,rfl⟩ := (Stage.accepts ..).mp ok
  exact ⟨rfl,_,rfl⟩

-- spec: elab.accessor-extent values.alias.tuple
theorem effect (ok : (stage g atUse ps).check es = .ok out) :
    (BundleCall.stage g (owner atUse)).check es = .ok out.result := by
  obtain ⟨_,_,a,h,rfl⟩ := (Stage.accepts ..).mp ok
  exact (Stage.accepts ..).mpr ⟨_,a,h⟩

-- spec: elab.accessor-extent values.alias.tuple
theorem smallest (i : Nat) (outer : List Nat) (pre tail : List Event)
    (stays : Stays (.statement i) pre)
    (done : Settles g .release (.ended xs env facts)) :
    (stage g ⟨i,outer,none⟩ ps).check (pre ++ .endOf (.statement i) :: tail) =
      .ok ⟨prelude g.key ps ++
        (pre.map Op.event ++ [.event (.endOf (.statement i)),.release g.key,.publish g.key] ++
          tail.map Op.event),ps.filterMap YieldColumns.own,.ended xs env facts⟩ := by
  rw [Stage.accepts]
  exact ⟨⟨⟨pre,some (.endOf (.statement i)),tail⟩,.release⟩,_,
    ⟨⟨stays,rfl,rfl⟩,by simp [Ends,Needed]⟩,done,rfl⟩

-- spec: elab.accessor-extent values.alias.tuple
theorem early (b : Nat) (alias : atUse.aliasBlock = some b) (why : Jump)
    (pre tail : List Event) (stays : Stays (.block b) pre) (exits : Scope.block b ∈ scopes)
    (done : Settles g .release (.ended xs env facts)) :
    (stage g atUse ps).check (pre ++ .jump why scopes :: tail) =
      .ok ⟨prelude g.key ps ++
        (pre.map Op.event ++ [.release g.key,.publish g.key,.event (.jump why scopes)] ++
          tail.map Op.event),ps.filterMap YieldColumns.own,.ended xs env facts⟩ := by
  rw [Stage.accepts]
  refine ⟨⟨⟨pre,some (.jump why scopes),tail⟩,.release⟩,_,?_,done,rfl⟩
  rw [owner,alias]
  exact ⟨⟨stays,exits,rfl⟩,by simp [Ends,Needed]⟩

end Reference.Validity.BundleLower
