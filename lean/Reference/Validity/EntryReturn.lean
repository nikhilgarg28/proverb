import Reference.Validity.EntryMerge

/-! The ordinary return checker has resolved origins. Starting with the returned roots, visit the stack of in-force holds from youngest to oldest. Each must be used by a result or by a younger necessary hold. Reaching any component transfers the entire parent with all its arguments. -/
namespace Reference.Validity.EntryReturn
open EntryMerge YieldColumns

-- spec: core.check.hold.exit
def names (h : Record) := h.parent.name :: h.components.map EntryMethod.Receiver.name

-- spec: core.check.hold.exit
def parents (h : Record) : List Nat := match h.origin with
  | .place p => [p.1]
  | .accessor _ args _ => args.map fun a => a.2.1

-- spec: core.check.hold.exit
def Needed (roots : List Nat) (h : Record) := ∃ n ∈ names h, n ∈ roots

-- spec: core.check.hold.exit
inductive Transfers : List Nat → Table → Prop where
  | nil : Transfers roots []
  | parent : Needed roots h → Transfers (parents h ++ roots) hs → Transfers roots (h :: hs)

-- spec: core.check.hold.exit
def visit (roots : List Nat) : Table → Bool
  | [] => true
  | h :: hs => (names h).any (EntryOpen.occurs roots) && visit (parents h ++ roots) hs

-- spec: core.check.hold.exit
theorem visited (roots : List Nat) (hs : Table) : visit roots hs = true ↔ Transfers roots hs := by
  induction hs generalizing roots with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons h hs ih =>
    simp only [visit,Bool.and_eq_true,List.any_eq_true,EntryOpen.occurs_iff,ih]
    exact ⟨fun ⟨a,b⟩ => .parent a b,fun x => by cases x with | parent a b => exact ⟨a,b⟩⟩

-- spec: core.check.hold.exit
def roots (v : View) := v.places.map fun x => x.2.root

-- spec: core.check.hold.exit
def Valid (v : View) (hs out : Table) := Transfers (roots v) hs ∧ out = hs

-- spec: core.check.hold.exit
def handoff (v : View) (hs : Table) : Except Unit Table :=
  if visit (roots v) hs then .ok hs else .error ()

-- spec: core.check.hold.exit
theorem handed (v : View) (hs out : Table) :
    handoff v hs = .ok out ↔ Valid v hs out := by
  rw [handoff,guard_success,visited,Except.ok.injEq,eq_comm (a := hs)]
  rfl

-- spec: core.check.hold.exit
def stage (v : View) := Stage.ofDecision (handoff v) (Valid v) (handed v)

-- spec: core.check.hold.exit
def accessor (ctx : YieldReturn.Scope) (ds : Layout) (hs : Table) :=
  (YieldReturn.stage ctx ds).thenDo
    (Stage.ofDecision (fun v => handoff v hs) (fun v => Valid v hs) (fun v => handed v hs))

-- spec: core.check.hold.exit
theorem through (ctx : YieldReturn.Scope) (ds : Layout) (hs : Table) (ps : List Piece) (out : Table) :
    (accessor ctx ds hs).check ps = .ok out ↔
      ∃ v, YieldReturn.Valid ctx ds ps v ∧ Transfers (roots v) hs ∧ out = hs := by
  rw [Stage.accepts]
  change (∃ v, (YieldReturn.stage ctx ds).valid ps v ∧ Valid v hs out) ↔ _
  simp only [← Stage.accepts,YieldReturn.accepted,Valid]

-- spec: core.check.hold.exit
theorem ordinary (none : v.places = []) :
    (stage v).check hs = .ok out ↔ hs = [] ∧ out = [] := by
  rw [Stage.accepts]
  change Valid v hs out ↔ _
  unfold Valid roots
  rw [none,List.map_nil]
  constructor
  · rintro ⟨h,rfl⟩
    cases h with
    | nil => exact ⟨rfl,rfl⟩
    | parent n _ => obtain ⟨_,_,bad⟩ := n; cases bad
  · rintro ⟨rfl,rfl⟩; exact ⟨.nil,rfl⟩

-- spec: core.check.hold.exit
theorem justified (ok : Transfers ns hs) (m : h ∈ hs) :
    Needed ns h ∨ ∃ child ∈ hs, Needed (parents child) h := by
  induction ok with
  | nil => cases m
  | @parent roots a as use _ ih =>
    rcases List.mem_cons.mp m with rfl|tail
    · exact .inl use
    rcases ih tail with ⟨n,x,y⟩|⟨child,mem,why⟩
    · rcases List.mem_append.mp y with z|z
      · exact .inr ⟨a,List.mem_cons_self,_,x,z⟩
      · exact .inl ⟨_,x,z⟩
    · exact .inr ⟨child,List.mem_cons_of_mem _ mem,why⟩

-- spec: core.check.hold.exit
theorem complete (ok : Valid v hs out) (m : h ∈ hs) :
    h ∈ out ∧ (Needed (roots v) h ∨ ∃ child ∈ out, Needed (parents child) h) := by
  rw [ok.2]; exact ⟨m,justified ok.1 m⟩

end Reference.Validity.EntryReturn
