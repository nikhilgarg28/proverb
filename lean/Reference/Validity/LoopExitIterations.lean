import Reference.Validity.LoopExitEarlier

/-! The template judgments in the kept-loop examples, after
assignments, exits and their targets have been resolved. A prior field of
none means no assignment on that path. Some [] is an actual reassignment. -/
namespace Reference.Validity.LoopExitIterations
open LoopExitEarlier LoopExitKept LoopExitCarry JoinFactFresh JoinFactExamples
open VersionRead VersionPath JoinFactLoop

-- spec: logic.kept.loop logic.kept
def reset (ids : List Nat) (later : List Nat := []) : Path :=
  ⟨.back,some (ids.map place),later.map place⟩

-- spec: logic.kept.loop logic.kept
def stale (ids : List Nat) : Path := ⟨.back,none,ids.map place⟩
-- spec: logic.kept.loop logic.kept
def exiting (ids : List Nat) (later : List Nat := []) : Path :=
  ⟨.broken,some (ids.map place),later.map place⟩

-- spec: logic.kept.loop logic.kept
def pass (p : Fact) (rs : List Path) (r : Path) :=
  loop p rs = .ok () ∧ fits p (route p zero r).supply = true

-- spec: logic.kept.loop logic.kept elab.join
theorem nested :
    pass template [exiting [1]] (exiting [1]) ∧
    pass template [reset [1,2,1] [3],exiting [1,2,1]] (exiting [1,2,1]) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

-- spec: logic.kept.loop logic.kept elab.join
theorem while_pass :
    pass template [again,⟨.condition,none,[]⟩] ⟨.condition,none,[]⟩ := ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept elab.join
theorem branches :
    pass template [exiting [2,1,1],reset [2,1,1]] (exiting [2,1,1]) := ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept elab.join
theorem returning :
    pass template [⟨.returned,some update,[]⟩,leave] leave := ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept elab.join
theorem twice :
    pass template [leave,again,leave] leave ∧
    check template (route template zero leave).supply [leave,again,leave] = .ok () :=
  ⟨⟨rfl,rfl⟩,rfl⟩

-- spec: logic.kept.loop logic.kept elab.join
theorem both_entries :
    let e := (route template zero (exiting [1])).supply
    Current template e ∧ check template e [leave,again,leave] = .ok () := ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept elab.join
theorem part :
    let out := exiting [2,1] [1]
    loop template [out,reset [2,1]] = .ok () ∧
    fits template (route template zero out).supply = false ∧
    fits num (route num zero out).supply = true := ⟨rfl,rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem normal : pass template [leave,again,leave] leave := ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem missed :
    loop template [reset [2,1] [3],stale [2,1,3],leave] = .error () := rfl

-- spec: logic.kept.loop logic.kept
def le := both 50 (name 1) (name 2)
-- spec: logic.kept.loop logic.kept
def inside := both 51 (name 1) (.app (.rigid 52) (name 2))
-- spec: logic.kept.loop logic.kept
def element := both 53 (name 3) (both 54 (name 2) (name 1))

-- spec: logic.kept.loop logic.kept
theorem count (i n : Nat) (ge : ¬ i < n) (kept : i ≤ n) :
    loop le [reset [1],⟨.condition,none,[]⟩] = .ok () ∧ i = n :=
  ⟨rfl,Nat.le_antisymm kept (Nat.le_of_not_gt ge)⟩

/-- Removing the assignment also removes the induction hypothesis.
The remaining exit condition alone does not imply equality. -/
-- spec: logic.kept.loop logic.facts.exits
theorem stale_count :
    let rs := [stale [1]]
    let c := {anyScope with before := [le]}
    assigns rs = false ∧ available (top c (rs.map edge)) le = false ∧
      ∃ i n : Nat, ¬i < n ∧ i ≠ n :=
  ⟨rfl,rfl,1,0,by decide,by decide⟩

-- spec: logic.kept.loop logic.kept
theorem range :
    loop inside [reset [1]] = .ok () ∧
    loop inside [exiting [1],stale [4],reset [1,4]] = .ok () ∧
    loop inside [reset [1,5],stale [5]] = .ok () := ⟨rfl,rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem range_missing : loop inside [reset [1],stale [1]] = .error () := rfl

-- spec: logic.kept.loop logic.kept
theorem indexed :
    let rs := [reset [1,3] [4],stale [4],exiting [1,3]]
    loop inside rs = .ok () ∧ pass element rs (exiting [1,3]) ∧
    loop element [exiting [1,3] [1],stale [4]] = .ok () ∧
    fits element (route element zero (exiting [1,1,3])).supply = true :=
  ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem element_lost : loop element [reset [3,1] [4,1],stale [4,1]] = .error () := rfl

-- spec: logic.kept.loop logic.kept
theorem left_side :
    let call := both 55 (name 2) (name 1)
    let bothFacts := both 43 le (both 53 call call)
    let every := both 56 (name 1) (.rigid 57)
    let rem := both 58 (name 1) (name 3)
    loop bothFacts [reset [1]] = .ok () ∧ loop every [reset [1]] = .ok () ∧
    loop rem [reset [1]] = .ok () ∧ loop (both 59 le rem) [reset [1]] = .ok () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
def continues (target here : Nat) (r : Path) : List Path :=
  if target = here then [r] else []

-- spec: logic.kept.loop logic.kept
theorem labeled :
    let outer := both 50 (name 1) (.rigid 10)
    let inner := both 51 (name 1) (.rigid 10)
    loop outer (continues 0 0 (reset [1]) ++ [reset [3,1]]) = .ok () ∧
    loop inner (continues 0 1 (reset [1]) ++ [reset [3]]) = .ok () :=
  ⟨rfl,rfl⟩

-- spec: logic.kept.loop logic.kept
theorem labeled_stale :
    loop (both 43 (both 50 (name 2) (name 1)) (both 50 (name 1) (.rigid 10)))
      (continues 0 0 (stale [2]) ++ [reset [1]]) = .error () := rfl

-- spec: logic.kept.loop logic.kept
theorem bad_entry :
    let p := both 53 (name 1) (name 2)
    let rs := [Path.mk .returned (some [place 1]) [],stale [3]]
    assigns rs = true ∧ check p ⟨zero,[place 1],read zero p⟩ rs = .error () := ⟨rfl,rfl⟩

end Reference.Validity.LoopExitIterations
