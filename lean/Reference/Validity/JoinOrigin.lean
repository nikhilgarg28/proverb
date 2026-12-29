import Reference.Validity.JoinCandidates
import Reference.Validity.JoinReach

/-! One resolved event history per source path. Histories start at
the most recent event, as in JoinFactPath. Every write supplies both
a target for the signature and a change to the fact history. -/
namespace Reference.Validity.JoinOrigin
open VersionPath JoinTarget JoinFactFresh JoinFactMerge

-- spec: elab.join
inductive Event where
  | write (w : Write)
  | assign (key : Nat)
  | learn (o : JoinFactPath.Origin) (p : Fact)

-- spec: elab.join
structure Arm (A : Type) where
  exit : End
  events : List Event
  site : A

variable {A : Type}

-- spec: elab.join
def changes : Event → List Write
  | .write w => [w]
  | _ => []

-- spec: elab.join logic.facts.exits
def effect : Event → List JoinFactPath.Action
  | .write w => [.write (region w)]
  | .assign _ => []
  | .learn o p => [.learn o p]

-- spec: elab.join logic.facts.exits
def path (a : Arm A) : Edge := ⟨a.exit,a.events.flatMap effect⟩

-- spec: elab.join
def trace (a : Arm A) : JoinReach.Path :=
  ⟨if reaches a.exit then .join else .elsewhere,a.events.flatMap changes⟩

-- spec: elab.join logic.facts.exits
theorem same_writes (a : Arm A) :
    JoinFactPath.footprint (path a).events = (trace a).effects.map region := by
  simp only [path,trace,JoinFactPath.footprint,List.flatMap_assoc,List.map_flatMap]
  congr 1
  funext e
  cases e <;> rfl

-- spec: elab.join
def arriving (xs : List (Arm A)) := xs.filter fun a => reaches a.exit

-- spec: elab.join logic.facts.exits
theorem arrival (a : Arm A) (xs : List (Arm A)) :
    a ∈ arriving xs ↔ a ∈ xs ∧ Arrives a.exit := by
  rw [arriving,List.mem_filter,arrives]

-- spec: elab.join logic.facts.exits
theorem live (xs : List (Arm A)) : Live (xs.map path) ↔ ∃ a, a ∈ arriving xs := by
  constructor
  · rintro ⟨_,m,r⟩
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact ⟨a,(arrival ..).mpr ⟨h,r⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨m,r⟩ := (arrival ..).mp h
    exact ⟨_,List.mem_map_of_mem m,r⟩

-- spec: elab.join
theorem counts (a : Arm A) :
    JoinReach.Counts .merge (trace a).dest ↔ Arrives a.exit := by
  rw [← JoinReach.counted,← arrives,trace]
  cases reaches a.exit <;> simp [JoinReach.counts]

-- spec: elab.join
theorem changed (a : Arm A) (w : Write) :
    w ∈ (trace a).effects ↔ Event.write w ∈ a.events := by
  change w ∈ a.events.flatMap changes ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e,m,h⟩
    cases e <;> simp [changes] at h
    exact h.symm ▸ m
  · exact fun m => ⟨_,m,List.mem_cons_self⟩

-- spec: elab.join
def Wrote (xs : List (Arm A)) (p : Place) :=
  ∃ a ∈ xs, Arrives a.exit ∧ ∃ w, Event.write w ∈ a.events ∧ Target w p

-- spec: elab.join
theorem reached (xs : List (Arm A)) (p : Place) :
    JoinReach.Wrote .merge (xs.map trace) p ↔ Wrote xs p := by
  constructor
  · rintro ⟨_,m,h,w,n,q⟩
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
    exact ⟨a,g,(counts _).mp h,w,(changed ..).mp n,q⟩
  · rintro ⟨a,g,h,w,n,q⟩
    exact ⟨_,List.mem_map_of_mem g,(counts _).mpr h,w,(changed ..).mpr n,q⟩

-- spec: elab.join
def assigned (k : Nat) : Event → Bool
  | .assign j => decide (k = j)
  | _ => false

-- spec: elab.join
def marks (xs : List (Arm A)) (k : Nat) :=
  xs.any fun a => a.events.any (assigned k)

-- spec: elab.join
theorem marked (xs : List (Arm A)) (k : Nat) :
    marks xs k = true ↔ ∃ a ∈ xs, Event.assign k ∈ a.events := by
  simp only [marks,List.any_eq_true]
  refine exists_congr fun a => and_congr Iff.rfl ?_
  constructor
  · rintro ⟨e,m,h⟩
    cases e <;> simp [assigned] at h
    exact h.symm ▸ m
  · intro m; exact ⟨_,m,by simp [assigned]⟩

end Reference.Validity.JoinOrigin
