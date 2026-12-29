import Reference.Validity.CarryLayout

/-! Source assignment histories after expression checking. A loop
parameter is in scope at the start of the body. Its incoming argument
at a continue is the last assignment on that path, or the parameter
itself when the path did not assign the binding. -/
namespace Reference.Validity.CarryFlow
open CarryParameter CarryLayout LoopExitBindings VersionPath JoinFactMerge

variable {K V : Type} [DecidableEq K]

-- spec: elab.kept
structure Path (K V : Type) where
  exit : End
  now : Versions
  writes : List (K × Value V)

-- spec: elab.kept
def put (s : K → Value V) (w : K × Value V) (k : K) :=
  if k = w.1 then w.2 else s k

-- spec: elab.kept
def arm (params : K → Value V) (r : Path K V) : Arm K (Site K V) :=
  ⟨r.exit,⟨r.now,r.writes.foldl put params⟩,fun k => r.writes.any (fun w => decide (w.1 = k))⟩

-- spec: elab.kept
def build (outer : List K) (entry : Site K V) (params : K → Value V) (rs : List (Path K V)) :
    Input K V := ⟨entry,rs.map (arm params),outer⟩

-- spec: elab.kept
def Untouched (k : K) (ws : List (K × Value V)) := ∀ w ∈ ws, w.1 ≠ k

-- spec: elab.kept
theorem retained (k : K) (ws : List (K × Value V)) (s : K → Value V) (h : Untouched k ws) :
    ws.foldl put s k = s k := by
  induction ws generalizing s with
  | nil => rfl
  | cons a ws ih =>
    rw [List.foldl_cons,ih _ (fun w m => h w (.tail _ m)),put,
      ite_eq_right (Ne.symm (h a (.head _)))]

-- spec: elab.kept
theorem latest (k : K) (v : Value V) (before after : List (K × Value V)) (s : K → Value V)
    (h : Untouched k after) :
    (before ++ (k,v) :: after).foldl put s k = v := by
  rw [List.foldl_append,List.foldl_cons,retained k after _ h,put,ite_eq_left rfl]

-- spec: elab.kept logic.kept.loop
theorem required_iff (outer : List K) (entry : Site K V) (params : K → Value V)
    (rs : List (Path K V)) (k : K) :
    k ∈ required (build outer entry params rs) ↔
      k ∈ outer ∧ ∃ r ∈ rs, ∃ w ∈ r.writes, w.1 = k := by
  simp only [required,build,List.mem_filter,marked,List.any_map,Function.comp_apply,arm,
    List.any_eq_true,decide_eq_true_eq]

-- spec: elab.kept
theorem passed (k : K) (params : K → Value V) (r : Path K V) (h : r.exit = .back)
    (v : Value V) (before after : List (K × Value V))
    (last : r.writes = before ++ (k,v) :: after) (unchanged : Untouched k after) :
    argument k (arm params r) = some v.term := by
  simp only [argument,arm,h,last,latest k v before after params unchanged]

-- spec: elab.kept
theorem forwarded (k : K) (params : K → Value V) (r : Path K V) (h : r.exit = .back)
    (unchanged : Untouched k r.writes) :
    argument k (arm params r) = some (params k).term := by
  simp only [argument,arm,h,retained k r.writes params unchanged]

end Reference.Validity.CarryFlow
