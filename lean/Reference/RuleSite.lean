import Reference.Walk

namespace Reference.Shared

structure Claims (α : Type) where
  checks : List (String × Bool) := []
  answers : List (String × α) := []
  permits : List String := []

structure Rule (Input Answer : Type) where
  id : String
  applies : Input → Bool
  says : Input → Claims Answer
  checkParts : List String := []

namespace RuleSite

inductive Failure where
  | reject (rules : List String)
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

-- Rule sites are small. Use structural sorting so the kernel can
-- normalize certificates with more than one answered part.
def lexChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then lexChars as bs else decide (a.toNat ≤ b.toNat)

def insertBy (key : α → String) (a : α) : List α → List α
  | [] => [a]
  | b :: rest =>
    if lexChars (key a).toList (key b).toList then a :: b :: rest
    else b :: insertBy key a rest

def sortBy (key : α → String) (xs : List α) := xs.foldr (insertBy key) []

def failed (claims : List (String × Claims α)) : List String :=
  sortBy id ((claims.filterMap fun (id,c) => if c.checks.any (! ·.2) then some id else none)
    |>.eraseDups)

def covered (part : String) (claims : List (String × Claims α)) : Bool :=
  claims.any fun (_,c) =>
    c.checks.any (·.1 == part) || c.answers.any (·.1 == part) || c.permits.contains part

def resolve [DecidableEq α] (required : List String) (claims : List (String × Claims α)) :
    Except Failure (List (String × α)) := do
  let parts := sortBy id (claims.flatMap fun (_,c) => c.answers.map Prod.fst).eraseDups
  for p in parts do
    let votes := sortBy Prod.fst (supplied p claims)
    if let .error (.conflict p a b) := mergePart p votes then
      throw (.gap (.conflict p a b))
  for (permitting,c) in claims do
    for part in c.permits do
      for (checking,other) in claims do
        if permitting != checking && other.checks.contains (part,false) then
          throw (.gap (.conflict part permitting checking))
  if let ids@(_::_) := failed claims then throw (.reject ids)
  if let some part := required.find? (!covered · claims) then throw (.gap (.silent part))
  (mergeAnswers parts (supplied · claims)).mapError .gap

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

def claims (enabled : Enabled) (input : ι) (rules : List (Rule ι α)) :=
  (rules.filter fun r => enabled r.id && r.applies input).map fun r => (r.id,r.says input)

def Valid [DecidableEq α] (rules : List (Rule ι α)) (required : List String)
    (input : ι) (candidate : List (String × α)) : Prop :=
  resolve required (claims allRules input rules) = .ok candidate

inductive RejectAs where
  | rule
  | gap (reason : String)
  | invalidCandidate (reason : String)

private def emit (stage : Stage) (site : String) (rejectAs : RejectAs)
    (found : List (String × Claims α)) (result : Except Failure (List (String × α)))
    (k : List (String × α) → Work β) : Work β :=
  let atSite := Node.at stage site
  let observed := fun (id,c) => c.checks.map fun (part,passed) => CheckResult.mk id part passed
  let summary := fun id => {atSite id with checks := found.flatMap observed}
  match result with
  | .error (.reject (id::ids)) =>
    match rejectAs with
    | .gap reason => .blocked (summary id) (.unmodelled reason)
    | .invalidCandidate reason => .invalidCandidate (summary id) reason
    | .rule => .reject {summary id with otherRules := ids}
  | .error (.reject []) => .blocked (atSite "") (.modelError "empty rejection")
  | .error (.gap why) => .blocked (summary "") why
  | .ok answers => found.foldr
      (fun (id,c) rest => .advance {atSite id with checks := observed (id,c)} rest) (k answers)

def run [DecidableEq α] (stage : Stage) (site : String) (required : List String)
    (input : ι) (rules : List (Rule ι α)) (rejectAs : RejectAs := .rule) :
    Build (List (String × α)) := ⟨fun enabled k =>
  let found := claims enabled input rules
  emit stage site rejectAs found (resolve required found) k⟩

private theorem resultAdvanceFold (xs : List ι) (node : ι → Node) (done : Work α) :
    (xs.foldr (fun a rest => Work.advance (node a) rest) done).result = done.result := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa [Work.result, Work.replay, allRules] using ih

theorem run_ok [DecidableEq α] {rules : List (Rule ι α)} {required input candidate}
    (ok : Valid rules required input candidate) (k : List (String × α) → Work β) :
    ((run stage site required input rules rejectAs).run allRules k).result = (k candidate).result := by
  unfold Valid at ok
  change (emit stage site rejectAs (claims allRules input rules)
    (resolve required (claims allRules input rules)) k).result = _
  rw [ok]
  unfold emit
  apply resultAdvanceFold

private theorem readyAdvanceFold (xs : List ι) (node : ι → Node) (done : Work α) :
    (xs.foldr (fun a rest => Work.advance (node a) rest) done).Ready ↔ done.Ready := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem run_ready [DecidableEq α] {rules : List (Rule ι α)} {required input candidate}
    (ok : Valid rules required input candidate) (k : List (String × α) → Work β) :
    ((run stage site required input rules rejectAs).run allRules k).Ready ↔ (k candidate).Ready := by
  unfold Valid at ok
  change (emit stage site rejectAs (claims allRules input rules)
    (resolve required (claims allRules input rules)) k).Ready ↔ _
  rw [ok]
  exact readyAdvanceFold _ _ _

theorem run_failed [DecidableEq α] {rules : List (Rule ι α)} {required input}
    (failed : resolve required (claims allRules input rules) = .error reason)
    (k : List (String × α) → Work β) :
    ((run stage site required input rules rejectAs).run allRules k).result ≠ .accept out := by
  change (emit stage site rejectAs (claims allRules input rules)
    (resolve required (claims allRules input rules)) k).result ≠ _
  rw [failed]
  cases reason with
  | gap why => simp [emit,Work.result,Work.replay]
  | reject ids =>
    cases ids <;> cases rejectAs <;> simp [emit,Work.result,Work.replay,allRules]

theorem accepted_valid [DecidableEq α] {rules : List (Rule ι α)} {required input candidate}
    (accepted : ((run stage site required input rules).run allRules Work.done).result =
      .accept candidate) : Valid rules required input candidate := by
  change (emit stage site .rule (claims allRules input rules)
    (resolve required (claims allRules input rules)) Work.done).result = _ at accepted
  generalize h : resolve required (claims allRules input rules) = decision at accepted
  cases decision with
  | ok answers =>
    unfold emit at accepted
    rw [resultAdvanceFold] at accepted
    cases accepted
    exact h
  | error failure =>
    cases failure with
    | reject ids => cases ids <;> simp [emit, Work.result, Work.replay, allRules] at accepted
    | gap why => simp [emit, Work.result, Work.replay] at accepted

def check [DecidableEq α] (stage : Stage) (site : String) (parts : List String)
    (input : ι) (rules : List (Rule ι α)) : Build Unit :=
  discard (run stage site parts input rules)

def modelError (stage : Stage) (site reason : String) : Build α :=
  ⟨fun _ _ => .blocked (Node.at stage site "") (.modelError reason)⟩

def silent (stage : Stage) (site part : String) : Build α :=
  ⟨fun _ _ => .blocked (Node.at stage site "") (.silent part)⟩

def one [DecidableEq α] (stage : Stage) (site part : String)
    (input : ι) (rules : List (Rule ι α)) : Build α := do
  let answers ← run stage site [part] input rules
  match answers.lookup part with
  | some a => pure a
  | none => silent stage site part

end RuleSite
end Reference.Shared
