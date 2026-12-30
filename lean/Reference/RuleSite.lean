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

def checkConflicts [DecidableEq α] (parts : List String)
    (claims : List (String × Claims α)) : Except Failure Unit := do
  for p in parts do
    let votes := sortBy Prod.fst (supplied p claims)
    if let .error (.conflict p a b) := mergePart p votes then
      throw (.gap (.conflict p a b))
  for (permitting,c) in claims do
    for part in c.permits do
      for (checking,other) in claims do
        if permitting != checking && other.checks.contains (part,false) then
          throw (.gap (.conflict part permitting checking))

private def answerKeys (claims : List (String × Claims α)) : List String :=
  sortBy id (claims.flatMap fun (_,c) => c.answers.map Prod.fst).eraseDups

def resolve [DecidableEq α] (required : List String) (claims : List (String × Claims α)) :
    Except Failure (List (String × α)) :=
  let parts := answerKeys claims
  match checkConflicts parts claims with
  | .error reason => .error reason
  | .ok () =>
    match failed claims with
    | ids@(_::_) => .error (.reject ids)
    | [] =>
      match required.find? (!covered · claims) with
      | some part => .error (.gap (.silent part))
      | none => (mergeAnswers parts (supplied · claims)).mapError .gap

private theorem mem_insertBy (key : α → String) (x v : α) (xs : List α) :
    x ∈ insertBy key v xs ↔ x = v ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertBy]
  | cons a rest ih =>
    simp only [insertBy]
    split
    · simp
    · simp [ih,or_left_comm]

private theorem mem_sortBy (key : α → String) (x : α) (xs : List α) :
    x ∈ sortBy key xs ↔ x ∈ xs := by
  unfold sortBy
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [mem_insertBy,ih]

private theorem no_failed_checks [DecidableEq α]
    (accepted : resolve required (claims : List (String × Claims α)) = .ok candidate) :
    failed claims = [] := by
  cases rejected : failed claims with
  | nil => rfl
  | cons head rest =>
    simp only [resolve,rejected] at accepted
    split at accepted <;> cases accepted

private theorem merged_answer_mem [DecidableEq α] (parts : List String)
    (votes : String → List (String × α)) (used : p ∈ parts)
    (vote : (tag,value) ∈ votes p) (merged : mergeAnswers parts votes = .ok answers) :
    answers.lookup p = some value := by
  induction parts generalizing answers with
  | nil => cases used
  | cons head rest ih =>
    cases first : mergePart head (votes head) with
    | error why =>
      simp only [mergeAnswers,first] at merged
      change Except.error why = .ok answers at merged
      cases merged
    | ok v =>
      cases remainder : mergeAnswers rest votes with
      | error why =>
        simp only [mergeAnswers,first,remainder] at merged
        change Except.error why = .ok answers at merged
        cases merged
      | ok tail =>
        simp only [mergeAnswers,first,remainder] at merged
        change Except.ok ((head,v)::tail) = .ok answers at merged
        cases merged
        by_cases same : p = head
        · subst head
          have consistent := (mergePart_ok (votes p)).mp first
          exact (List.lookup_cons_self).trans (congrArg some (consistent.2 _ vote).symm)
        · have different : (p == head) = false := beq_eq_false_iff_ne.mpr same
          rw [List.lookup_cons,different]
          exact ih ((List.mem_cons.mp used).resolve_left same) remainder

private theorem accepted_merges [DecidableEq α] {found : List (String × Claims α)}
    (accepted : resolve required found = .ok answers) :
    mergeAnswers (answerKeys found) (supplied · found) = .ok answers := by
  have passed := no_failed_checks accepted
  simp only [resolve,passed] at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · cases h : mergeAnswers (answerKeys found) (supplied · found) with
      | error why => simp [h,Except.mapError] at accepted
      | ok a => simpa [h,Except.mapError] using accepted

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

private theorem contributes {rules : List (Rule ι α)} {enabled : Enabled} {input}
    (registered : rule ∈ rules) (on : enabled rule.id = true) (applies : rule.applies input = true) :
    (rule.id,rule.says input) ∈ claims enabled input rules :=
  List.mem_map.mpr ⟨rule,List.mem_filter.mpr ⟨registered,by simp [on,applies]⟩,rfl⟩

/-- Every check contributed by an enabled and applicable rule holds if
the site accepts. Additional rules may reject or conflict with this site. -/
theorem accepted_check [DecidableEq α] {rules : List (Rule ι α)} {enabled : Enabled} {input required candidate}
    (accepted : resolve required (claims enabled input rules) = .ok candidate)
    (registered : rule ∈ rules) (on : enabled rule.id = true) (applies : rule.applies input = true)
    (check : (part,passed) ∈ (rule.says input).checks) : passed = true := by
  cases passed with
  | true => rfl
  | false =>
    have active := contributes registered on applies
    have fails : (rule.says input).checks.any (! ·.2) = true :=
      List.any_eq_true.mpr ⟨(part,false),check,rfl⟩
    have found : rule.id ∈ failed (claims enabled input rules) := by
      unfold failed
      rw [mem_sortBy,List.mem_eraseDups]
      exact List.mem_filterMap.mpr ⟨_,active,by simp [fails]⟩
    rw [no_failed_checks accepted] at found
    cases found


/-- A supplied answer survives a successful resolution at its named part. -/
theorem accepted_answer [DecidableEq α] {rules : List (Rule ι α)} {enabled : Enabled} {input required candidate}
    (accepted : resolve required (claims enabled input rules) = .ok candidate)
    (registered : rule ∈ rules) (on : enabled rule.id = true) (applies : rule.applies input = true)
    (answer : (part,value) ∈ (rule.says input).answers) :
    candidate.lookup part = some value := by
  have active := contributes registered on applies
  apply merged_answer_mem (tag := rule.id) (merged := accepted_merges accepted)
  · rw [answerKeys,mem_sortBy,List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨_,active,List.mem_map.mpr ⟨_,answer,rfl⟩⟩
  · apply List.mem_flatMap.mpr
    exact ⟨_,active,List.mem_filterMap.mpr ⟨_,answer,by simp⟩⟩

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

theorem accepted_site [DecidableEq α] {rules : List (Rule ι α)} {required input}
    (accepted : ((run stage site required input rules rejectAs).run allRules k).result = .accept out) :
    ∃ answers, Valid rules required input answers ∧ (k answers).result = .accept out := by
  cases resolved : resolve required (claims allRules input rules) with
  | ok actual =>
    rw [run_ok resolved] at accepted
    exact ⟨actual,resolved,accepted⟩
  | error why =>
    change (emit stage site rejectAs (claims allRules input rules)
      (resolve required (claims allRules input rules)) k).result = _ at accepted
    rw [resolved] at accepted
    cases why with
    | gap _ => simp [emit,Work.result,Work.replay] at accepted
    | reject ids => cases ids <;> cases rejectAs <;>
        simp [emit,Work.result,Work.replay,allRules] at accepted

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

theorem one_selected [DecidableEq α] {rules : List (Rule ι α)} {input : ι} {a : α}
    (accepted : Build.Yields (one stage site part input rules) a) :
    ∃ answers, Valid rules [part] input answers ∧ answers.lookup part = some a := by
  unfold one at accepted
  change ((run _ _ _ _ _).run allRules _).result = _ at accepted
  obtain ⟨answers,checked,picked⟩ := accepted_site accepted
  cases found : answers.lookup part with
  | none =>
    simp [found,silent,Work.result,Work.replay] at picked
  | some value =>
    simp only [found] at picked
    change Work.Outcome.accept value = Work.Outcome.accept a at picked
    cases picked
    exact ⟨answers,checked,found⟩

end RuleSite
end Reference.Shared
