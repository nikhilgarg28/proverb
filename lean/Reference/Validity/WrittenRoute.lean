import Reference.Validity.WrittenEffect

/-! Each written path contributes its destination and whether the
entering evidence survived. Branches are choices even for literal guards.
A transfer skips the rest of a sequence but crosses its enclosing cleanups. -/
namespace Reference.Validity.WrittenRoute
open WrittenEffect JoinFactFresh

-- spec: elab.loop.writes
inductive Exit where
  | next
  | returning
  | leave (target : Nat)
  | again (target : Nat)
  deriving DecidableEq

-- spec: elab.loop.writes
structure Route where
  exit : Exit
  clean : Bool
  deriving DecidableEq

-- spec: elab.loop.writes
abbrev Paths := Route → Prop

-- spec: elab.loop.writes
def Exact (rs : List Route) (P : Paths) := ∀ r, r ∈ rs ↔ P r

-- spec: elab.loop.writes
def combine (b : Bool) (r : Route) : Route := ⟨r.exit,b && r.clean⟩

-- spec: elab.loop.writes
inductive Then (P Q : Paths) : Paths where
  | away : P r → r.exit ≠ .next → Then P Q r
  | next : P ⟨.next,b⟩ → Q r → Then P Q (combine b r)

-- spec: elab.loop.writes
def seq (xs ys : List Route) := xs.flatMap fun r =>
  if r.exit = .next then ys.map (combine r.clean) else [r]

-- spec: elab.loop.writes
theorem sequence (x : Exact xs P) (y : Exact ys Q) :
    Exact (seq xs ys) (Then P Q) := by
  intro r
  rw [seq,List.mem_flatMap]
  constructor
  · rintro ⟨⟨dest,b⟩,h,m⟩
    split at m
    · next live =>
      change dest = .next at live
      subst dest
      obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
      exact .next ((x _).mp h) ((y _).mp k)
    · next away =>
      obtain rfl := List.mem_singleton.mp m
      exact .away ((x _).mp h) away
  · intro h
    cases h with
    | away path dead => exact ⟨_,(x _).mpr path,by simp [dead]⟩
    | next left right => exact ⟨_,(x _).mpr left,by
        rw [ite_eq_left rfl]; exact List.mem_map_of_mem ((y _).mpr right)⟩

-- spec: elab.loop.writes
theorem choice (x : Exact xs P) (y : Exact ys Q) :
    Exact (xs ++ ys) (fun r => P r ∨ Q r) := by
  intro r; rw [List.mem_append,x,y]

-- spec: elab.loop.writes
def Through (p : Fact) (P : Paths) (es : List Effect) (r : Route) :=
  ∃ q, P q ∧ r.exit = q.exit ∧ (r.clean = true ↔ q.clean = true ∧ Unchanged p es)

-- spec: elab.loop.writes
def close (p : Fact) (xs : List Route) (es : List Effect) :=
  xs.map (combine (safe p es))

-- spec: elab.loop.writes
theorem cleanup (p : Fact) (x : Exact xs P) (es : List Effect) :
    Exact (close p xs es) (Through p P es) := by
  intro r
  rw [close,List.mem_map,Through]
  refine exists_congr fun q => ?_
  rw [x]
  apply and_congr_right
  intro _
  cases r with
  | mk d b =>
    simp only [combine,Route.mk.injEq]
    rw [eq_comm (a := q.exit),eq_comm (a := safe p es && q.clean),Bool.eq_iff_iff (a := b)]
    simp only [Bool.and_eq_true,safe_iff,and_comm]

end Reference.Validity.WrittenRoute
