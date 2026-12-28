import Reference.Validity.NameList
import Reference.Validity.StrategyCycle

/-! The dependency projection of a resolved declaration. A join
contains both subexpressions, including suspended alternatives.
Other syntax is irrelevant to this projection. A name contributes a
use before a step decides whether it has any equation to offer. -/
namespace Reference.Validity.NameGraph
open StrategyCycle NameGrant

-- spec: logic.strategy.names
inductive Tree where
  | empty
  | call (key : Nat)
  | opening (key : Nat)
  | run (key : Nat)
  | names (paths : List Path)
  | join (left right : Tree)

-- spec: logic.strategy.names
inductive Occurs : Tree → Kind → Nat → Prop where
  | call : Occurs (.call k) .call k
  | opening : Occurs (.opening k) .opening k
  | run : Occurs (.run k) .run k
  | name : p ∈ ps → Occurs (.names ps) .name p.key
  | left : Occurs l kind k → Occurs (.join l r) kind k
  | right : Occurs r kind k → Occurs (.join l r) kind k

-- spec: logic.strategy.names
def edges (id : Nat) : Tree → List Edge
  | .empty => []
  | .call k => [⟨id,k,.call⟩]
  | .opening k => [⟨id,k,.opening⟩]
  | .run k => [⟨id,k,.run⟩]
  | .names ps => ps.map fun p => ⟨id,p.key,.name⟩
  | .join a b => edges id a ++ edges id b

-- spec: logic.strategy.names
theorem member (id : Nat) (t : Tree) (e : Edge) :
    e ∈ edges id t ↔ e.source = id ∧ Occurs t e.kind e.target := by
  rcases e with ⟨s,k,kind⟩
  constructor
  · induction t with
    | empty => intro h; cases h
    | call | opening | run =>
      intro h
      cases List.mem_singleton.mp h
      exact ⟨rfl,by constructor⟩
    | names paths =>
      intro h
      obtain ⟨p,mem,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨rfl,.name mem⟩
    | join a b l r =>
      intro h
      rcases List.mem_append.mp h with left|right
      · exact ⟨(l left).1,.left (l left).2⟩
      · exact ⟨(r right).1,.right (r right).2⟩
  · change s = id ∧ Occurs t kind k → _
    rintro ⟨rfl,yes⟩
    induction yes with
    | call | opening | run => exact .head _
    | name mem => exact List.mem_map.mpr ⟨_,mem,rfl⟩
    | left _ ih => exact List.mem_append_left _ ih
    | right _ ih => exact List.mem_append_right _ ih

-- spec: logic.strategy.names
abbrev Declarations := List (Nat × Tree)

-- spec: logic.strategy.names
def graph (ds : Declarations) : List Edge := ds.flatMap (fun d => edges d.1 d.2)

-- spec: logic.strategy.names
theorem generated (ds : Declarations) (e : Edge) :
    e ∈ graph ds ↔ ∃ t, (e.source,t) ∈ ds ∧ Occurs t e.kind e.target := by
  rw [graph,List.mem_flatMap]
  constructor
  · rintro ⟨⟨id,t⟩,mem,yes⟩
    obtain ⟨rfl,hit⟩ := (member id t e).mp yes
    exact ⟨t,mem,hit⟩
  · rintro ⟨t,mem,hit⟩
    exact ⟨_,mem,(member ..).mpr ⟨rfl,hit⟩⟩

-- spec: logic.strategy.names
theorem named (c : OpeningAccess.Caller) (id : Nat) (r : NameList.Request)
    (out : List Grant) (ok : NameList.Valid c r out) :
    edges id (.names r.paths) = (out.map key).map (fun k => ⟨id,k,.name⟩) := by
  rw [NameList.uses _ _ _ ok.2.2,List.map_map]
  rfl

-- spec: logic.strategy.names
inductive Reaches (ds : Declarations) : Nat → Nat → Prop where
  | same : Reaches ds a a
  | next : (a,t) ∈ ds → Occurs t kind b → Reaches ds b z → Reaches ds a z

-- spec: logic.strategy.names
theorem reaches (ds : Declarations) (x z : Nat) :
    Walk (graph ds) ((graph ds).map Edge.source) x z ↔ Reaches ds x z := by
  constructor
  · intro path
    induction path with
    | same => exact .same
    | step edge _ _ ih =>
      obtain ⟨_,mem,hit⟩ := (generated ..).mp edge
      exact .next mem hit ih
  · intro path
    induction path with
    | same => exact .same
    | @next a t kind b _ mem hit _ ih =>
      have h := (generated ds ⟨a,b,kind⟩).mpr ⟨t,mem,hit⟩
      exact .step h (List.mem_map_of_mem h) ih

-- spec: logic.strategy.names
def Circular (ds : Declarations) :=
  ∃ a t b, (a,t) ∈ ds ∧ (Occurs t .name b ∨ Occurs t .run b) ∧ Reaches ds b a

-- spec: logic.strategy.names
theorem detected (ds : Declarations) :
    cyclic (graph ds) = true ↔ Circular ds := by
  rw [StrategyCycle.detected]
  constructor
  · rintro ⟨⟨a,b,k⟩,mem,kind,path⟩
    obtain ⟨t,decl,hit⟩ := (generated ..).mp mem
    refine ⟨a,t,b,decl,?_,(reaches ..).mp path⟩
    change Occurs t k b at hit
    change k = .name ∨ k = .run at kind
    rcases kind with rfl|rfl
    · exact .inl hit
    · exact .inr hit
  · rintro ⟨a,t,b,mem,hit,path⟩
    rcases hit with name|run
    · exact ⟨⟨a,b,.name⟩,(generated ..).mpr ⟨t,mem,name⟩,.inl rfl,(reaches ..).mpr path⟩
    · exact ⟨⟨a,b,.run⟩,(generated ..).mpr ⟨t,mem,run⟩,.inr rfl,(reaches ..).mpr path⟩

-- spec: logic.strategy.names
def stage : Stage Declarations (List Edge) Unit :=
  ⟨fun ds es => ¬ Circular ds ∧ graph ds = es,fun ds _ => Circular ds,
    fun ds => if cyclic (graph ds) then .error () else .ok (graph ds),
    fun ds es => by rw [← detected]; cases cyclic (graph ds) <;> simp,
    fun ds e => by cases e; rw [← detected]; cases cyclic (graph ds) <;> simp⟩

end Reference.Validity.NameGraph
