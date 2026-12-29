import Reference.FinishSource
namespace Reference.Shared
open Proverb.CoreSpec
variable {T L : Type} [DecidableEq T]

-- Each offered term must still typecheck under the supplied Logic.
-- None from linear is an unavailable solver, never evidence against a goal.
structure Search (T L : Type) where
  fact : List (String × L) → L → Option T
  compute : L → Option T
  linear : List (String × L) → L → Option T

def Need.holds (env : String → Nat) : Need → Bool
  | .apart x y => env x != env y
  | .bound x n => env x < n
  | .lt x y => env x < env y

-- Witness candidates only. Validate all assumptions AND falsify the goal.
def counter (ns : List Need) (q : Need) : Bool :=
  let env := match q with
    | .bound x n => fun y => if y == x then n else 0
    | _ => fun _ => 0
  (match q with | .bound _ n => decide (n < 2^64) | _ => true) &&
    ns.all (Need.holds env) && !q.holds env

-- spec: logic.hole logic.hole.fact elab.hole
inductive Fill (K : Logic T L) (search : Search T L) (ns : List Need)
    (s : Flow T L) (q : Need) : Except Problem T → Prop
  | fact : search.fact s.logic (q.prop K) = some t →
      K.hasType s.logic t (q.prop K) → Fill K search ns s q (.ok t)
  | compute : search.fact s.logic (q.prop K) = none → search.compute (q.prop K) = some t →
      K.hasType s.logic t (q.prop K) → Fill K search ns s q (.ok t)
  | linear : search.fact s.logic (q.prop K) = none → search.compute (q.prop K) = none →
      search.linear s.logic (q.prop K) = some t → K.hasType s.logic t (q.prop K) →
      Fill K search ns s q (.ok t)
  | refuted : search.fact s.logic (q.prop K) = none → search.compute (q.prop K) = none →
      search.linear s.logic (q.prop K) = none → counter ns q = true →
      Fill K search ns s q (.error (.reject "elab.hole"))
  | deferred : search.fact s.logic (q.prop K) = none → search.compute (q.prop K) = none →
      search.linear s.logic (q.prop K) = none → counter ns q = false →
      Fill K search ns s q (.error (.gap "linear"))

abbrev Body := Stmt

def invoke (f : String) (args : List (Arg T L)) (apart : List T) (rest : Body T L)
    (posts : List String := []) : Body T L :=
  .var "$tmp" (.tuple []) (.assign (.loc "$tmp")
    (.call {callee := .fn f} args [] posts apart) (.endE "$tmp" rest))

-- spec: values.drop
inductive Close : List (Cleanup T L) → Body T L → Body T L → Prop
  | nil : Close [] k k
  | drop {c : Call T L} : Close cs k out →
      Close (.drop ⟨.loc x,[]⟩ c :: cs) k (invoke c.target [.val (.move (.loc x))] [] out)
  | endLocal : Close cs k out → Close (.endLocal x :: cs) k (.endE x out)

-- The join certificate supplies the erased arguments of Checks.join.
def split (c : String) (_unavailable _moved : List String) (yes no k : Body T L) : Body T L :=
  .join "$join" [] [] k (.case (.copy (.loc c)) "$arm" [("true", none, yes),("false", none, no)])

def combine (c : String) (j : JoinSummary T L) (a b k : Except Problem (Body T L)) :
    Except Problem (Body T L) := do
  return split c j.unavailable j.moved (← a) (← b) (← k)

def pair (f x i j : String) (posts : List String) (a b d : Except Problem T) (k : Except Problem (Body T L)) :
    Except Problem (Body T L) := do
  let elem := fun z h => Arg.mut (.elem (.loc x) (.copy (.loc z)) h)
  return invoke f [elem i (← a), elem j (← b)] [← d] (← k) posts

-- spec: elab.table elab.join elab.element values.exclusive.elements
inductive Lower (K : Logic T L) (search : Search T L) (ns : List Need) :
    Plan T L → Body T L → Except Problem (Body T L) → Prop
  | done : Lower K search ns .done k (.ok k)
  | fault : Lower K search ns (.fault p) k (.error p)
  | ret : Close cs (.ret o []) out → Lower K search ns (.ret o cs) k (.ok out)
  | bind : Lower K search ns p k out → Lower K search ns (.bind x ty o p) k
      (out.map fun r => .var x ty (.assign (.loc x) (.use o) r))
  | call {c : Call T L} : Lower K search ns p k out →
      Lower K search ns (.call c o p) k (out.map fun r => invoke c.target [.val o] [] r)
  | result {c : Call T L} : Close cs (.ret (.copy (.loc "$value")) []) k' →
      Lower K search ns (.result c o ty cs) k
        (.ok (.var "$value" ty (.assign (.loc "$value")
          (.call {callee := .fn c.target} [.val o] [] [] []) k')))
  | elements {c : Call T L} : Fill K search ns c.before (.bound i n) a →
      Fill K search ns c.before (.bound j n) b → Fill K search ns c.before (.apart i j) d →
      Lower K search ns p k out →
      Lower K search ns (.elements c x i j n p) k (pair c.target x i j c.posts a b d out)
  | branch {j : JoinSummary T L} {l r : Arrival T L} :
      j.incoming.lookup "true" = some l → j.incoming.lookup "false" = some r →
      Close l.cleanup (.jump "$join" []) lk → Close r.cleanup (.jump "$join" []) rk →
      Lower K search ns a lk left → Lower K search ns b rk right → Lower K search ns p k out →
      Lower K search ns (.branch c j a b p) k (combine c j left right out)

-- Each stage consumes the previous stage's witness. The only acceptance
-- constructor requires Core's own judgment for the actual output.
inductive Core (K : Logic T L) (p : Input) : Except Problem (Body T L) → Status → Prop
  | checked : FnChecks K (declarations K p.world) (p.header.sig K) b → Core K p (.ok b) none
  | stopped : Core K p (.error e) (some e)

inductive Pipeline (K : Logic T L) (search : Search T L) (e : Enabled) (p : Input) : Status → Prop
  | disabled : missing e p = some id' → Pipeline K search e p (some (.gap id'))
  | typing : missing e p = none → Each (duties p) v → v = some err → Pipeline K search e p (some err)
  | run : missing e p = none → Each (duties p) v → v = none →
      Source K p.world p.header (initial K p.header) p.body plan t →
      Lower K search p.header.needs plan (.ret (.const .unit) []) out →
      Core K p out r → Pipeline K search e p r

theorem missing_unique {K : Logic T L} {search : Search T L} {e : Enabled} {p : Input}
    (h : missing e p = some tag) (d : Pipeline K search e p r) : r = some (.gap tag) := by
  cases d with
  | disabled h' => rw [h] at h'; cases h'; rfl
  | typing h' | run h' => simp [h] at h'

def withoutRule (tag : String) : Enabled := fun id => id != tag

-- Removing ANY duty in the syntax has exactly one possible outcome.
-- This also rules out a second accepting or rejecting derivation.
theorem remove_one (K : Logic T L) (search : Search T L) {p : Input}
    (required : d ∈ duties p) :
    Pipeline K search (withoutRule d.id) p r ↔ r = some (.gap d.id) := by
  have miss : missing (withoutRule d.id) p = some d.id := by
    unfold missing
    cases found : (duties p).find? (fun a => !withoutRule d.id a.id) with
    | none =>
      have no := List.find?_eq_none.mp found d required
      simp [withoutRule] at no
    | some a =>
      have same := List.find?_some found
      simpa [withoutRule] using same
  exact ⟨missing_unique miss, fun eq => eq.symm ▸ Pipeline.disabled miss⟩

end Reference.Shared
