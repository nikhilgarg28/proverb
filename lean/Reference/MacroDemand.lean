import Reference.MacroDecls

/-! Declaring helpers may use dictionaries supplied after the checker
has already visited their bodies. Model the two insertion directions
in the Rust worklist. A history lists successful insertions newest first.
A source identifies an evidence subtree together with its caller. -/
namespace Reference.MacroDecls.Demand

structure Request where
  frame : Nat
  site : Nat
  member : Nat
  deriving DecidableEq

/-- Frames distinguish argument tuples even at the same source site.
A projection also belongs to the request that selected its parent. -/
inductive Position where
  | function (frame index : Nat)
  | projected (request : Request) (instanceId index : Nat)
  deriving DecidableEq

inductive Event where
  | supply (p : Position) (source : Nat)
  | request (p : Position) (r : Request)
  deriving DecidableEq

/-- On insertion, match just the opposite entries already at this position. -/
def queued (p : Position) (s : Nat) (r : Request) : List Event → Prop
  | [] => False
  | e :: es =>
    (e = .supply p s ∧ .request p r ∈ es) ∨
    (e = .request p r ∧ .supply p s ∈ es) ∨ queued p s r es

theorem queued_iff (p : Position) (s : Nat) (r : Request) (es : List Event) :
    queued p s r es ↔ .supply p s ∈ es ∧ .request p r ∈ es := by
  induction es with
  | nil => simp [queued]
  | cons e es ih =>
    rw [queued, ih, List.mem_cons, List.mem_cons]
    constructor
    · rintro (⟨rfl, hr⟩ | ⟨rfl, hs⟩ | ⟨hs, hr⟩)
      · exact ⟨.inl rfl, .inr hr⟩
      · exact ⟨.inr hs, .inl rfl⟩
      · exact ⟨.inr hs, .inr hr⟩
    · rintro ⟨hs, hr⟩
      rcases hs with h | h
      · subst e
        exact .inl ⟨rfl, hr.resolve_left (by simp)⟩
      rcases hr with h' | h'
      · exact .inr (.inl ⟨h'.symm,h⟩)
      · exact .inr (.inr ⟨h,h'⟩)

/-- For an immutable call, solving two requests in its frame can only
use the corresponding entries of its own argument tuple. Recursive
joins deliberately allow multiple suppliers and are outside this lemma. -/
theorem paired {es : List Event} {frame i j s t : Nat} {r q : Request}
    {args : Array Nat}
    (closed : ∀ k v, .supply (.function frame k) v ∈ es → args[k]? = some v)
    (left : queued (.function frame i) s r es)
    (right : queued (.function frame j) t q es) :
    args[i]? = some s ∧ args[j]? = some t :=
  ⟨closed i s ((queued_iff ..).mp left).1, closed j t ((queued_iff ..).mp right).1⟩

/-- The checker resolves each source and requested method. Forwarding
may pass through a projected implementation slot before reaching a body. -/
inductive Answer where
  | forward (p : Position)
  | body (id : Nat)
  | terminal -- imported, unavailable, or without a local body

abbrev Resolve := Nat → Request → Answer

inductive Route (es : List Event) (resolve : Resolve) (r : Request) : Position → Nat → Prop where
  | found {p s f} : .supply p s ∈ es → resolve s r = .body f → Route es resolve r p f
  | via {p s q f} : .supply p s ∈ es → resolve s r = .forward q →
      Route es resolve r q f → Route es resolve r p f

/-- At exhaustion, each queued pair has either propagated the original
request (including its diagnostic site), reached the selected body,
or terminated outside the local helper graph. -/
def Drained (es : List Event) (resolve : Resolve) (visited : Nat → Prop) : Prop :=
  ∀ p s r, queued p s r es →
    match resolve s r with
    | .forward q => .request q r ∈ es
    | .body f => visited f
    | .terminal => True

theorem route_visited {es resolve visited p f r}
    (done : Drained es resolve visited) (path : Route es resolve r p f)
    (asked : .request p r ∈ es) : visited f := by
  induction path with
  | found supplied target =>
    have h := done _ _ _ ((queued_iff ..).mpr ⟨supplied, asked⟩)
    simpa [target] using h
  | via supplied target _ ih =>
    have h := done _ _ _ ((queued_iff ..).mpr ⟨supplied, asked⟩)
    exact ih (by simpa [target] using h)

/-- The checker must record every reachable local call as either a
direct visit or a request with a route to the selected implementation.
Only reached callers need that property. -/
theorem covers {roots : List HelperUse} {calls : Calls HelperUse} {es resolve visited}
    (done : Drained es resolve visited)
    (start : ∀ i ∈ roots, visited i.functionId)
    (edges : ∀ i j, visited i.functionId → .localHelper j ∈ calls i →
      visited j.functionId ∨ ∃ p r, .request p r ∈ es ∧ Route es resolve r p j.functionId)
    (i : HelperUse) (h : Reached roots calls i) : visited i.functionId := by
  induction h with
  | root mem => exact start _ mem
  | step _ edge ih =>
    rcases edges _ _ ih edge with direct | ⟨_, _, req, path⟩
    · exact direct
    · exact route_visited done path req

end Reference.MacroDecls.Demand
