import Reference.Validity.DecidableInstance
import Reference.Validity.DecidableLibrary

/-! RFC 0113 fixtures at the field, header and instantiation boundaries. -/
namespace Reference.Validity.DeriveDecisionCases
open DerivedRelation DecidableMember DecidableRequest DecidableDerive DecidableInstance
open DecidableLibrary

-- spec: gen.derive.decidable-eq
def two : Schema Bool := ⟨.pair (.field false) (.field true),by
  intro i; cases i <;> simp [Shape.fields]⟩

-- spec: gen.derive.decidable-eq
def taggedHeader (site : Site) : Header Bool :=
  ⟨site,fun i => ⟨if i then [] else [0],false,false,true⟩,[0]⟩

-- spec: gen.derive.decidable-eq
theorem targets (site : Site) : derive two (taggedHeader site) = .ok ⟨site,[0]⟩ := rfl

-- spec: gen.derive.decidable-eq
def tagged (modelBound : Bool) : Context (fun _ : Bool => Nat) :=
  ⟨taggedHeader .structuralModel,
   fun site _ => match site with | .logicalType => !modelBound | .structuralModel => modelBound,
   fun _ => some natural⟩

-- spec: gen.derive.decidable-eq
def payload (x tag : Nat) :
    { _v : Value (fun _ : Bool => Nat) two.root two.root // True } :=
  ⟨.pair (.field x) (.field tag),trivial⟩

-- spec: gen.derive.decidable-eq
theorem tagged_model (x y t u : Nat) :
    evaluate two (fun _ => True) (tagged true) (payload x t) (payload y u) =
      .ok (Nat.beq x y && Nat.beq t u) := rfl

-- spec: gen.derive.decidable-eq
theorem wrong_site (x t : Nat) :
    evaluate two (fun _ => True) (tagged false) (payload x t) (payload x t) = .error () := rfl

-- spec: gen.derive.decidable-eq
def one : Schema Unit := ⟨.field (),by intro i; cases i; exact .head _⟩

-- spec: gen.derive.decidable-eq
def small : Value (fun _ : Unit => Nat) one.root one.root → Prop
  | .field n => n < 10

-- spec: gen.derive.decidable-eq logic.prop.match.proof
theorem omitted (x y : Nat) (h : x < 10) (k : y < 10) :
    (generate (fun _ => natural) small).same ⟨.field x,h⟩ ⟨.field y,k⟩ = Nat.beq x y := rfl

-- spec: gen.derive.decidable-eq
def object : Shape Unit :=
  .either .unit (.either (.field ()) (.pair (.field ()) (.field ())))

-- spec: gen.derive.decidable-eq
abbrev Object := Value (fun _ : Unit => Nat) object object

-- spec: gen.derive.decidable-eq
def rect (w h : Nat) : Object := .right (.right (.pair (.field w) (.field h)))

-- spec: gen.derive.decidable-eq logic.decide.known
theorem rectangle : same (fun _ => natural) (rect 1 2) (rect 1 3) = false := rfl

-- spec: gen.derive.decidable-eq
def tree : Schema Unit :=
  ⟨.either .unit (.pair .recur (.pair (.field ()) .recur)),by
    intro i; cases i; simp [Shape.fields]⟩

-- spec: gen.derive.decidable-eq
abbrev Tree := Value (fun _ : Unit => Object) tree.root tree.root

-- spec: gen.derive.decidable-eq
def node (l : Tree) (s : Object) (r : Tree) : Tree :=
  .right (.pair (.roll l) (.pair (.field s) (.roll r)))

-- spec: gen.derive.decidable-eq
def treeFields (_ : Unit) : Entry Object := ⟨same (fun _ => natural),identity _⟩

-- spec: gen.derive.decidable-eq logic.decide.known
theorem not_leaf (l : Tree) (s : Object) (r : Tree) :
    same treeFields (node l s r) (.left .unit) = false := rfl

-- spec: gen.derive.decidable-eq
theorem direct_child (l r : Tree) (s : Object) :
    same treeFields (node l s r) (node r s l) = true ↔ l = r := by
  rw [identity]
  constructor
  · intro h; unfold node at h; cases h; rfl
  · rintro rfl; rfl

-- spec: gen.derive.decidable-eq
def color : Schema Empty :=
  ⟨.either .unit (.either .unit .unit),fun i => nomatch i⟩

-- spec: gen.derive.decidable-eq
abbrev Color := Value (fun _ : Empty => Unit) color.root color.root

-- spec: gen.derive.decidable-eq logic.decide.decider
def cost (v : Color) : Nat := if same (fun i => nomatch i) v (.left .unit) then 1 else 2

-- spec: gen.derive.decidable-eq logic.decide.known logic.decide.decider
theorem cost_cases :
    cost (.left .unit) = 1 ∧ cost (.right (.left .unit)) = 2 ∧
      cost (.right (.right .unit)) = 2 := ⟨rfl,rfl,rfl⟩

-- spec: gen.derive.decidable-eq
theorem claim :
    derive two ⟨.logicalType,fun i => ⟨[],false,false,!i⟩,[]⟩ = .error () := rfl

-- spec: gen.derive.decidable-eq
theorem dependent :
    derive two ⟨.logicalType,fun i => ⟨[],i,false,true⟩,[]⟩ = .error () := rfl

-- spec: gen.derive.decidable-eq
theorem nested :
    derive one ⟨.logicalType,fun _ => ⟨[],false,true,true⟩,[]⟩ = .error () := rfl

end Reference.Validity.DeriveDecisionCases
