import Reference.Walk

namespace Reference.Shared

structure Claims (α : Type) where
  checks : List Bool := []
  answers : List (String × α) := []

structure Rule (Input Answer : Type) where
  id : String
  applies : Input → Bool
  says : Input → Claims Answer

namespace RuleSite

inductive Failure where
  | reject (rule : String)
  | gap (reason : Gap)
  deriving DecidableEq, Repr

-- Each pair carries the rule ID that supplied its value.
def mergePart [DecidableEq α] (part : String) :
    List (String × α) → Except Gap α
  | [] => .error (.silent part)
  | (id,v)::rest =>
    match rest.find? (fun (_,w) => decide (w ≠ v)) with
    | none => .ok v
    | some (other,_) => .error (.conflict part id other)

theorem mergePart_ok [DecidableEq α] (xs : List (String × α)) :
    mergePart part xs = .ok v ↔ xs ≠ [] ∧ ∀ a ∈ xs, a.2 = v := by
  cases xs with
  | nil => simp [mergePart]
  | cons x xs =>
    rw [mergePart]
    cases h : xs.find? (fun (_,w) => decide (w ≠ x.2)) with
    | none =>
      have same : ∀ a ∈ xs, (a : String × α).2 = x.2 := by
        intro a m
        apply Classical.byContradiction
        intro ne
        exact (List.find?_eq_none.mp h a m) (decide_eq_true ne)
      simp only [Except.ok.injEq, List.forall_mem_cons]
      exact ⟨fun e => ⟨List.cons_ne_nil _ _, e, fun a m => (same a m).trans e⟩, fun h => h.2.1⟩
    | some y =>
      constructor
      · intro bad; cases bad
      · intro ⟨_,agrees⟩
        have neq := List.find?_some h
        simp only [decide_eq_true_eq] at neq
        exact False.elim (neq ((agrees y (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h))).trans
        (agrees x List.mem_cons_self).symm))

def supplied (part : String) (claims : List (String × Claims α)) : List (String × α) :=
  claims.flatMap fun (id,c) => c.answers.filterMap fun (p,v) =>
    if p = part then some (id,v) else none

def mergeAnswers [DecidableEq α] (parts : List String) (votes : String → List (String × α)) :
    Except Gap (List (String × α)) := do
  match parts with
  | [] => pure []
  | part :: rest =>
    let v ← mergePart part (votes part)
    let tail ← mergeAnswers rest votes
    pure ((part,v)::tail)

def resolve [DecidableEq α] (required : List String) (claims : List (String × Claims α)) :
    Except Failure (List (String × α)) := do
  let parts := claims.flatMap fun (_,c) => c.answers.map Prod.fst
  for p in parts.eraseDups do
    if let .error (.conflict p a b) := mergePart p (supplied p claims) then
      throw (.gap (.conflict p a b))
  if let some (id,_) := claims.find? (fun (_,c) => c.checks.any (· == false)) then
    throw (.reject id)
  (mergeAnswers required (supplied · claims)).mapError .gap

-- Success for each named part is invariant under any permutation of
-- contributions, independently of how many parts the site requires.
theorem merge_order [DecidableEq α] (h : a.Perm b) :
    mergePart (α := α) part a = .ok v ↔ mergePart part b = .ok v := by
  rw [mergePart_ok, mergePart_ok]
  exact ⟨fun ⟨n,m⟩ => ⟨fun e => n (List.length_eq_zero_iff.mp (h.length_eq.trans (congrArg List.length e))),
      fun x hx => m x (h.mem_iff.mpr hx)⟩,
    fun ⟨n,m⟩ => ⟨fun e => n (List.length_eq_zero_iff.mp (h.length_eq.symm.trans (congrArg List.length e))),
      fun x hx => m x (h.mem_iff.mp hx)⟩⟩

theorem mergeAnswers_order [DecidableEq α] {left right : String → List (String × α)}
    (perm : ∀ part, (left part).Perm (right part)) (parts : List String) :
    mergeAnswers parts left = .ok values ↔ mergeAnswers parts right = .ok values := by
  have forward (a b : String → List (String × α)) (p : ∀ part, (a part).Perm (b part))
      (ps : List String) (out : List (String × α)) (ok : mergeAnswers ps a = .ok out) :
      mergeAnswers ps b = .ok out := by
    induction ps generalizing out with
    | nil => exact ok
    | cons part rest ih =>
      rw [mergeAnswers] at ok ⊢
      cases h : mergePart part (a part) with
      | error err => rw [h] at ok; cases ok
      | ok v =>
        rw [h] at ok
        rw [((merge_order (p part)).mp h)]
        cases hRest : mergeAnswers rest a with
        | error err => change (mergeAnswers rest a >>= _) = _ at ok; rw [hRest] at ok; cases ok
        | ok vs =>
          change (mergeAnswers rest a >>= _) = _ at ok
          rw [hRest] at ok
          change Except.ok ((part,v)::vs) = .ok out at ok
          cases ok
          change (mergeAnswers rest b >>= _) = _
          rw [ih _ hRest]
          rfl
  exact ⟨forward left right perm parts values,
         forward right left (fun part => (perm part).symm) parts values⟩

def run [DecidableEq α] (stage : Stage) (site : String) (required : List String)
    (input : ι) (rules : List (Rule ι α)) : Build (List (String × α)) := ⟨fun enabled k =>
  let claims := (rules.filter fun r => enabled r.id && r.applies input).map fun r => (r.id,r.says input)
  let atSite := Node.mk stage site
  match resolve required claims with
  | .error (.reject id) => .reject (atSite id)
  | .error (.gap why) => .blocked (atSite "") why
  | .ok answers => claims.foldr (fun (id,_) rest => .advance (atSite id) rest) (k answers)⟩

def silent (stage : Stage) (site part : String) : Build α :=
  ⟨fun _ _ => .blocked ⟨stage,site,""⟩ (.silent part)⟩

def one [DecidableEq α] (stage : Stage) (site part : String)
    (input : ι) (rules : List (Rule ι α)) : Build α := do
  let answers ← run stage site [part] input rules
  match answers.lookup part with
  | some a => pure a
  | none => silent stage site part

end RuleSite
end Reference.Shared
