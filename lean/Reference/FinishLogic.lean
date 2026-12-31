import Reference.FinishLower
import Proverb.CoreSpec.Exec

/-! A concrete instance for the tests, outside the judgments. No text
encoding of propositions. Only the represented terms have typing rules. -/
namespace Reference.Shared.Sample
open Proverb.CoreSpec

inductive Term where
  | var (x : String)
  | boundProof (i n : Nat)
  | apartProof (i j : Nat)
  | reflexivity (t : Term)
  | symmetry (proof : Term)
  | trans (first second : Term)
  | unfoldDef (name : String)
  | numeral (n : Nat)
  | value (c : Const)
  | field (base : Term) (f : String)
  | setField (base : Term) (f : String) (value : Term)
  | elem (base i : Term)
  | write (base i newValue : Term)
  | opaque
  deriving DecidableEq

def Term.readField (f : String) : Term → Term
  | .setField base name v => if f == name then v else base.readField f
  | t => .field t f

def Term.index : Term → Term
  | .value (.int (.ofNat n) _ false _) => .numeral n
  | t => t

inductive SortOf where
  | equal (x y : Term)
  | definition (ty : Ty) (rhs : Term)
  | snap (ty : Ty) | lt (i j : Term) | ne (i j : Term) | arm (cond : Term) (tag : String) | unavailable
  deriving DecidableEq

def infer (ctx : List (String × SortOf)) : Term → Option SortOf
  | .var x => (ctx.lookup x).map fun
    | .definition ty _ => .snap ty
    | ty => ty
  | .value (.int _ w s z) => some (.snap (.int w s z))
  | .value (.bool _) => some (.snap .bool)
  | .value _ => some (.snap .unit)
  | .unfoldDef x => do
    let .definition _ t ← ctx.lookup x | none
    return .equal (.var x) t
  | .boundProof i n => if i < n then some (.lt (.numeral i) (.numeral n)) else none
  | .apartProof i j => if i ≠ j then some (.ne (.numeral i) (.numeral j)) else none
  | .reflexivity t => some (.equal t t)
  | .symmetry p => do
    match ← infer ctx p with
    | .ne i j => return .ne j i
    | .equal i j => return .equal j i
    | _ => none
  | .trans p q => do
    let .equal a b ← infer ctx p | none
    match ← infer ctx q with
    | .equal c d => if b = c then some (.equal a d) else none
    | .lt c d => if b.index = c then some (.lt a.index d) else none
    | _ => none
  | _ => none

def lookup (ctx : List (String × SortOf)) (q : SortOf) : Option Term :=
  (ctx.find? fun p => decide (p.2 = q)).map (fun p => .var p.1)

-- A partial interpretation. Missing inputs request a choice from the
-- search. Unsupported syntax has no interpretation in this fragment.
namespace Counter
inductive Key where
  | var (name : String)
  | field (owner : Nat) (name : String)
  | elem (owner index : Nat)
  deriving DecidableEq

abbrev Env := List (Key × Nat)
abbrev Eval := Except (Option Key)

def read (env : Env) (key : Key) : Eval Nat :=
  match env.lookup key with
  | some n => .ok n
  | none => .error (some key)

-- Composite values only identify projection owners. They cannot be
-- compared directly, since equal fields would force equal records.
def fits (ty : Ty) (n : Nat) : Bool :=
  match ty with
  | .bool => n <= 1
  | .int w signed _ => n < 2^(if signed then w-1 else w)
  | .record _ | .array .. => true
  | _ => false

abbrev Ctx := List (String × SortOf)

def assigned (env : Env) (key : Key) (ty : Ty) : Eval (Ty × Nat) := do
  let n ← read env key
  if !fits ty n then throw none
  return (ty,n)

def value (w : World) (ctx : Ctx) (env : Env) : Term → Eval (Ty × Nat)
  | .var x => match ctx.lookup x with
    | some (.snap ty) | some (.definition ty _) => assigned env (.var x) ty
    | _ => .error none
  | .numeral n => .ok (Ty.word,n)
  | .value (.int (.ofNat n) bits s z) =>
    let t := Ty.int bits s z
    if fits t n then .ok (t,n) else .error none
  | .value (.bool b) => .ok (.bool,if b then 1 else 0)
  | .field t f => do
    let (.record name,id) ← value w ctx env t | throw none
    let some record := w.records.lookup name | throw none
    let some ty := record.fields.lookup f | throw none
    assigned env (.field id f) ty
  | .elem t i => do
    let (.array elem len,id) ← value w ctx env t | throw none
    let (.int ..,idx) ← value w ctx env i | throw none
    if idx >= len then throw none
    assigned env (.elem id idx) elem
  | _ => .error none

def scalar (w : World) (ctx : Ctx) (env : Env) (t : Term) : Eval Nat := do
  match ← value w ctx env t with
  | (.int ..,n) | (.bool,n) => return n
  | _ => throw none

def holds (w : World) (ctx : Ctx) (env : Env) : SortOf → Eval Bool
  | .snap _ => .ok true
  | .equal a b => do return (← scalar w ctx env a) == (← scalar w ctx env b)
  | .ne a b => do return (← scalar w ctx env a) != (← scalar w ctx env b)
  | .lt a b => do return decide ((← scalar w ctx env a) < (← scalar w ctx env b))
  | .arm t tag => do
    if tag != "true" && tag != "false" then throw none
    let (.bool,b) ← value w ctx env t | throw none
    return b == (if tag == "true" then 1 else 0)
  | .definition .. | .unavailable => .error none

def constraint (entry : String × SortOf) : SortOf :=
  match entry.2 with
  | .definition _ t => .equal (.var entry.1) t
  | fact => fact

def satisfies (w : World) (env : Env) (ctx : List (String × SortOf)) : Eval Bool :=
  ctx.allM fun entry =>
    match entry.2, env.lookup (.var entry.1) with
    | .snap ty, some n => .ok (fits ty n)
    | _, _ => holds w ctx env (constraint entry)

def check (w : World) (env : Env) (ctx : List (String × SortOf)) (goal : SortOf) : Eval Bool := do
  if ← satisfies w env ctx then return !(← holds w ctx env goal)
  return false

def Follows (w : World) (ctx : List (String × SortOf)) (goal : SortOf) : Prop :=
  ∀ env, satisfies w env ctx = .ok true → holds w ctx env goal = .ok true

theorem refutes {w env ctx goal} (ok : check w env ctx goal = .ok true) :
    ¬ Follows w ctx goal := by
  intro entails
  cases h : satisfies w env ctx with
  | error => simp [check,h,bind,Except.bind] at ok
  | ok b =>
    cases b with
    | false => simp [check,h,bind,Except.bind,pure,Except.pure] at ok
    | true => simp [check,h,entails env h,bind,Except.bind,pure,Except.pure] at ok

def literals : Term → List Nat
  | .numeral n | .value (.int (.ofNat n) ..) => [n,n+1,n-1]
  | .field a _ => literals a
  | .elem a b => literals a ++ literals b
  | _ => []

def choices : SortOf → List Nat
  | .equal a b | .lt a b | .ne a b => literals a ++ literals b
  | _ => []

-- Stop after a bounded number of partial assignments, even for a
-- contradictory context. Only a successful evaluation licenses refusal.
def find (ctx : Ctx) (goal : SortOf) (w : World := {}) : Bool := Id.run do
  let ns := ([0,1] ++ choices goal ++ ctx.flatMap (fun (pair : String × SortOf) => choices (constraint pair))).eraseDups
  let mut todo : List Env := [[]]
  for _ in [:256] do
    let env :: rest := todo | break
    todo := rest
    match check w env ctx goal with
    | .ok true => return true
    | .error (some k) => todo := (ns.filter (· < 2^64)).map (fun n => (k,n)::env) ++ rest
    | _ => pure ()
  return false

end Counter

-- Explore the equivalence class of the requested left side. Each newly
-- reached term carries its derivation. At most one edge per equality
-- is needed on a simple path.
def equalityChain (ctx : List (String × SortOf)) (x y : Term) : Option Term := Id.run do
  if x = y then return none -- compute supplies reflexivity
  let edges := ctx.flatMap fun (entry : String × SortOf) =>
    let proof := match entry.2 with
      | .definition .. => Term.unfoldDef entry.1
      | _ => Term.var entry.1
    match Counter.constraint entry with
    | .equal a b => [(a,b,proof), (b,a,Term.symmetry proof)]
    | _ => []
  let mut reached := [(x,Term.reflexivity x)]
  for _ in [:ctx.length] do
    let count := reached.length
    for (a,b,proof) in edges do
      let some path := reached.lookup a | continue
      if (reached.lookup b).isSome then continue
      let next := if a = x then proof else Term.trans path proof
      if b = y then return some next
      reached := (b,next)::reached
    if reached.length == count then break
  return none

-- Transport a bound along a chain of local definitions.
def boundFromDef (ctx : List (String × SortOf)) (n : Term) : Nat → Term → Option Term
  | 0, _ => none
  | fuel+1, .var x => do
    let .definition _ rhs ← ctx.lookup x | none
    let i := rhs.index
    let prior ← lookup ctx (.lt i n) <|> boundFromDef ctx n fuel i
    return .trans (.unfoldDef x) prior
  | _, .numeral i => do
    let .numeral len := n | none
    guard (i < len)
    return .boundProof i len
  | _, _ => none

def search : Search Term SortOf where
  fact ctx q := lookup ctx q <|> match q with
    | .lt (.var x) n => boundFromDef ctx n (ctx.length+1) (.var x)
    | .equal x y => equalityChain ctx x y
    | .ne i j => (lookup ctx (.ne j i)).map Term.symmetry
    | _ => none
  compute
    | .lt (.numeral i) (.numeral n) => if i < n then some (.boundProof i n) else none
    | .ne (.numeral i) (.numeral j) => if i ≠ j then some (.apartProof i j) else none
    | .equal x y => if x = y then some (.reflexivity x) else none
    | _ => none
  linear _ _ := none
  counter w ctx q := Counter.find ctx q w

def snapTy : CTy Term SortOf → Ty
  | .int w s z => .int w s z
  | .bool => .bool
  | .named name .. => .record name
  | .array t (.lit n) => .array (snapTy t) n
  | _ => .unit

def logic : Logic Term SortOf where
  var := .var
  hasType ctx t A := infer ctx t = some A
  snap t := .snap (snapTy t)
  eqAt _ x y := some (.equal x y)
  subst σ A := match A with
    | .equal (.var x) (.var y) => .equal ((σ.terms.lookup x).getD (.var x)) ((σ.terms.lookup y).getD (.var y))
    | .equal (.var x) y => .equal ((σ.terms.lookup x).getD (.var x)) y
    | other => other
  substTm _ t := t
  mentionsFinal _ := false
  occurs _ _ := false
  occursTm x t := decide (t = .var x)
  typeVarContext _ _ := []
  conv _ _ A B := A = B
  convTy _ _ A B := A = B
  const := .value
  fnAddr _ := .opaque
  part
    | t, .field f => t.readField f
    | t, .elem i => .elem t i
    | _, _ => .opaque
  withPart
    | _, t, .field f, g => .setField t f (g (t.readField f))
    | _, t, .elem i, g => .write t i (g (.elem t i))
    | _, _, _, _ => .opaque
  len _ _ := .opaque
  count _ _ := .opaque
  lenOf
    | .lit n => .numeral n
    | .param x => .var x
  elem _ t i _ := .elem t i
  range _ _ _ _ _ := .opaque
  indexFits _ _ := .opaque
  struct _ fields := fields.foldl (fun base (name,v) => .setField base name v) .opaque
  variant _ _ _ := .opaque
  tuple _ _ := .opaque
  array _ _ := .opaque
  repeated _ _ _ := .opaque
  constParam := .var
  isVariant _ _ _ := .unavailable
  variantEq _ t v _ := .arm t v
  falseProp := .unavailable
  indexModel _ i := i.index
  primValue _ _ _ _ _ := none
  defined A t := match A with | .snap ty => .definition ty t | _ => A
  inBounds := .lt
  rangeIn _ _ _ := .unavailable
  ne := .ne
  outside _ _ _ := .unavailable
  rangesApart _ _ _ _ := .unavailable

private theorem lookup_visible (hidden : List String) (ctx : List (String × SortOf)) (x : String)
    (found : (ctx.filter fun (name,_) => name ∉ hidden).lookup x = some ty) :
    ctx.lookup x = some ty := by
  have visible : x ∉ hidden := by
    obtain ⟨before,after,shape,_⟩ := List.lookup_eq_some_iff.mp found
    have member : (x,ty) ∈ ctx.filter (fun (name,_) => name ∉ hidden) := by
      rw [shape]
      simp
    exact of_decide_eq_true (List.mem_filter.mp member).2
  induction ctx with
  | nil => exact found
  | cons head rest ih =>
    obtain ⟨name,kind⟩ := head
    by_cases matchName : x = name
    · subst name
      simpa [visible] using found
    · have differs : (x == name) = false := beq_eq_false_iff_ne.mpr matchName
      by_cases excluded : name ∈ hidden
      · simpa [List.lookup_cons,differs] using ih (by simpa [excluded] using found)
      · simpa [List.lookup_cons,differs] using ih (by simpa [excluded,List.lookup_cons,differs] using found)

private theorem infer_visible (hidden : List String) (ctx : List (String × SortOf)) (proof : Term)
    (found : infer (ctx.filter fun (name,_) => name ∉ hidden) proof = some ty) :
    infer ctx proof = some ty := by
  induction proof generalizing ty with
  | var x =>
    unfold infer at found ⊢
    cases hv : (ctx.filter fun (name,_) => name ∉ hidden).lookup x with
    | none => rw [hv] at found; cases found
    | some kind =>
      rw [hv] at found
      rw [lookup_visible hidden ctx x hv]
      exact found
  | value c => cases c <;> exact found
  | unfoldDef x =>
    unfold infer at found ⊢
    cases hv : (ctx.filter fun (name,_) => name ∉ hidden).lookup x with
    | none => rw [hv] at found; cases found
    | some kind =>
      rw [hv] at found
      rw [lookup_visible hidden ctx x hv]
      exact found
  | boundProof i n => exact found
  | apartProof i j => exact found
  | reflexivity t => exact found
  | symmetry prior ih =>
    unfold infer at found ⊢
    cases premise : infer (ctx.filter fun (name,_) => name ∉ hidden) prior with
    | none =>
      rw [premise] at found
      cases found
    | some kind =>
      rw [premise] at found
      rw [ih premise]
      exact found
  | trans p q ihp ihq =>
    unfold infer at found ⊢
    cases hp : infer (ctx.filter fun (name,_) => name ∉ hidden) p with
    | none => rw [hp] at found; cases found
    | some a =>
      rw [hp] at found
      rw [ihp hp]
      cases hq : infer (ctx.filter fun (name,_) => name ∉ hidden) q with
      | none =>
        rw [hq] at found
        cases a <;> cases found
      | some b =>
        rw [hq] at found
        rw [ihq hq]
        exact found
  | _ => cases found

theorem fragmentLogicLaws : LogicLaws logic := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro σ ty
    induction ty using Ty.rec (motive_2 := fun ts =>
      CTy.substAll σ.types (logic.substTm σ) (logic.subst σ) (logic.substEv σ) (Ty.coreFields ts)
        = Ty.coreFields ts) with
    | array elem n ih =>
      change CTy.array (logic.substTy σ elem.core) (.lit n) = .array elem.core (.lit n)
      rw [ih]
    | tuple ts ih =>
      change CTy.tuple (CTy.substAll σ.types (logic.substTm σ) (logic.subst σ) (logic.substEv σ)
        (Ty.coreFields ts)) = CTy.tuple (Ty.coreFields ts)
      rw [ih]
    | cons t ts elem rest =>
      change logic.substTy σ t.core ::
        CTy.substAll σ.types (logic.substTm σ) (logic.subst σ) (logic.substEv σ)
          (Ty.coreFields ts) = t.core :: Ty.coreFields ts
      rw [elem, rest]
    | _ => rfl
  · exact fun hidden ctx proof _ => infer_visible hidden ctx proof

-- The executable oracle for this concrete logic and these declarations.
-- This check is separate from the kernel-checked corpus certificates.
def oracle (w : World) : Oracle Term SortOf where
  memberBounds _ _ := true
  writtenLevelsOk _ _ := true
  levelsOk _ _ _ := true
  proofType _ := fun | .snap _ | .definition .. => false | _ => true
  hasType ctx t A := decide (infer ctx t = some A)
  conv _ _ a b := decide (a = b)
  convTy _ _ a b := a == b
  same _ a b := decide (a = b)
  implements _ _ := false
  proves _ _ _ _ := false
  copy := w.copies
  plain t := !w.cleanup t
  droppable := w.cleanup
  dependedOn _ _ := false
  destructible _ _ := true
  dropImpl := w.hasDrop
  complete _ := true
  erasable _ := false
  var := some ∘ Term.var

def checkedCore (p : Input) (task : Work (Body Term SortOf)) : Status := Id.run do
  match task.result with
  | .accept body =>
    match checkFn logic (declarations logic p.world) (oracle p.world) (p.header.sig logic) body with
    | .ok _ => return none
    | .error e => return some (.modelError s!"Core at {e.path}: {e}")
  | out => return status out

def checkedStatus (p : Input) : Status := checkedCore p (program logic search p)

def verdict (ps : List Input) : Status := ps.findSome? checkedStatus

end Reference.Shared.Sample
