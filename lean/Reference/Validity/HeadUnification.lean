import Reference.Validity.HeadInstance
import Reference.Validity.NoSpecialization
import Reference.GenericQueries

/-! Each transition of the structural unifier must preserve the existence
of a common instance, or decide it. The supply of names used in the
termination argument comes from the input equations. -/
namespace Reference.Validity.HeadUnification
open Proverb.GenericHead HeadInstance

-- spec: core.check.trait
def Feasible (eqs : Equations) : Prop := ∃ env, Satisfies env eqs

-- spec: core.check.trait
private def Justified (before : Equations) : Reduction → Prop
  | .stop answer => Feasible before ↔ answer = true
  | .simplify next | .bindVar _ next => Feasible before ↔ Feasible next

-- spec: core.check.trait
private theorem swap (p q : Pattern) (rest : Equations) :
    Feasible ((p, q) :: rest) ↔ Feasible ((q, p) :: rest) := by
  simp [Feasible, Satisfies, eq_comm]

-- spec: core.check.trait
private theorem orient {a b : Equations} (same : Feasible a ↔ Feasible b) (out : Reduction) :
    Justified a out ↔ Justified b out := by
  cases out <;> simp only [Justified, same]

-- spec: core.check.trait
private theorem bind_step (v : Nat) (p : Pattern) (rest : Equations)
    (proper : ∀ env, occurs v p = true → env v ≠ instanceOf env p) :
    Justified ((.variable v, p) :: rest) (bindVariable v p rest) := by
  cases seen : occurs v p with
  | false => simpa only [bindVariable, seen, Bool.false_eq_true, ↓reduceIte, Justified, Feasible]
      using eliminate v p rest seen
  | true =>
    simp only [bindVariable, seen, ↓reduceIte, Justified]
    change Feasible ((.variable v, p) :: rest) ↔ false = true
    constructor
    · rintro ⟨env, ok⟩
      exact (proper env seen (ok _ List.mem_cons_self)).elim
    · intro no; contradiction

-- spec: core.check.trait
private theorem nodes_iff (f g : String) (xs ys : List Pattern) (rest : Equations) :
    Feasible ((.node f xs, .node g ys) :: rest) ↔
      f = g ∧ xs.length = ys.length ∧ Feasible (xs.zip ys ++ rest) := by
  constructor
  · rintro ⟨env, h⟩
    obtain ⟨key, arity, ok⟩ := (decompose env f g xs ys rest).mp h
    exact ⟨key, arity, env, ok⟩
  · rintro ⟨key, arity, env, h⟩
    exact ⟨env, (decompose env f g xs ys rest).mpr ⟨key, arity, h⟩⟩

-- spec: core.check.trait gen.impl.no-specialization
theorem transition (eqs : Equations) : Justified eqs (reduce eqs) := by
  cases eqs with
  | nil =>
    change Feasible [] ↔ true = true
    exact ⟨fun _ => rfl, fun _ => ⟨fun _ => .node "" [], by simp [Satisfies]⟩⟩
  | cons head tail =>
    obtain ⟨p, q⟩ := head
    cases p with
    | «variable» x =>
      cases q with
      | «variable» y =>
        by_cases h : x = y
        · subst y
          simp [reduce, Justified, Feasible, Satisfies]
        · simpa [reduce, h] using bind_step x (.variable y) tail (fun _ seen => by
            simp [occurs, h] at seen)
      | node g ys => exact bind_step x (.node g ys) tail (fun env => cyclic env x g ys)
    | node f xs =>
      cases q with
      | «variable» y =>
        exact (orient (swap (.node f xs) (.variable y) tail) _).mpr
          (bind_step y (.node f xs) tail (fun env => cyclic env y f xs))
      | node g ys =>
        by_cases h : f = g ∧ xs.length = ys.length
        · obtain ⟨key, arity⟩ := h
          simpa [reduce, Justified, key, arity] using nodes_iff f g xs ys tail
        · have no : ¬Feasible ((.node f xs, .node g ys) :: tail) :=
            fun yes => h ⟨((nodes_iff ..).mp yes).1, ((nodes_iff ..).mp yes).2.1⟩
          simp [reduce, Justified, h, no]

/-! Termination is measured lexicographically. Eliminating a variable
removes a name from the finite supply. Every other recursive step removes
one equation or two constructors. The accounting data are proof-only. -/

mutual
-- spec: core.check.trait
private def tokens : Pattern → List (Option Nat)
  | .variable n => [some n]
  | .node _ ps => none :: argTokens ps

-- spec: core.check.trait
private def argTokens : List Pattern → List (Option Nat)
  | [] => []
  | p :: ps => tokens p ++ argTokens ps
end

-- spec: core.check.trait
private def work : Equations → List (Option Nat)
  | [] => []
  | (p, q) :: rest => tokens p ++ tokens q ++ work rest

-- spec: core.check.trait
private theorem work_append (xs ys : Equations) : work (xs ++ ys) = work xs ++ work ys := by
  induction xs with
  | nil => simp [work]
  | cons pair xs ih =>
    obtain ⟨p,q⟩ := pair
    simp only [List.cons_append, work, ih, List.append_assoc]

mutual
-- spec: core.check.trait
private theorem token_occurs (v : Nat) (p : Pattern) : occurs v p = true ↔ some v ∈ tokens p := by
  cases p with
  | «variable» n => simp [occurs, tokens]
  | node _ ps => simpa [occurs, tokens] using token_occurs_args v ps

-- spec: core.check.trait
private theorem token_occurs_args (v : Nat) (ps : List Pattern) :
    occursInArgs v ps = true ↔ some v ∈ argTokens ps := by
  cases ps with
  | nil => simp [occursInArgs, argTokens]
  | cons p ps => simp only [occursInArgs, Bool.or_eq_true, token_occurs v p,
      token_occurs_args v ps, argTokens, List.mem_append]
end

-- spec: core.check.trait
private def expand (f : Nat → Pattern) : Option Nat → List (Option Nat)
  | none => [none]
  | some n => tokens (f n)

mutual
-- spec: core.check.trait
private theorem subst_tokens (f : Nat → Pattern) (p : Pattern) :
    tokens (substitute f p) = (tokens p).flatMap (expand f) := by
  cases p with
  | «variable» n => simp [substitute, tokens, expand]
  | node name ps => simp [substitute, tokens, expand, subst_arg_tokens f ps]

-- spec: core.check.trait
private theorem subst_arg_tokens (f : Nat → Pattern) (ps : List Pattern) :
    argTokens (substituteArgs f ps) = (argTokens ps).flatMap (expand f) := by
  cases ps with
  | nil => simp [substituteArgs, argTokens]
  | cons p ps => simp [substituteArgs, argTokens, subst_tokens f p, subst_arg_tokens f ps]
end

-- spec: core.check.trait
private theorem propagated_work (v : Nat) (t : Pattern) (rest : Equations) :
    work (propagate v t rest) = (work rest).flatMap (expand (fun x => if v == x then t else .variable x)) := by
  induction rest with
  | nil => simp [propagate, work]
  | cons pair rest ih =>
    obtain ⟨p, q⟩ := pair
    change work ((replace v t p, replace v t q) :: propagate v t rest) = _
    simp [work, replace, subst_tokens, ih]

-- spec: core.check.trait
private theorem zip_work (xs ys : List Pattern) (arity : xs.length = ys.length) :
    (work (xs.zip ys)).Perm (argTokens xs ++ argTokens ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [work, argTokens]
  | cons x xs ih =>
    cases ys with
    | nil => simp at arity
    | cons y ys =>
      have prior := ih ys (by simpa using arity)
      have lifted := prior.append_left (tokens x ++ tokens y)
      have swapped := (List.perm_append_comm_assoc (tokens y) (argTokens xs) (argTokens ys)).append_left (tokens x)
      have reorder : ((tokens x ++ tokens y) ++ (argTokens xs ++ argTokens ys)).Perm
          ((tokens x ++ argTokens xs) ++ (tokens y ++ argTokens ys)) := by
        simpa only [List.append_assoc] using swapped
      simpa only [List.zip_cons_cons, work, argTokens] using lifted.trans reorder

-- spec: core.check.trait
private def Scoped (free : List Nat) (eqs : Equations) : Prop :=
  ∀ n, some n ∈ work eqs → n ∈ free

-- spec: core.check.trait
private theorem bind_scope (v : Nat) (t : Pattern) (rest : Equations) (free : List Nat)
    (mem : v ∈ free) (inType : ∀ n, some n ∈ tokens t → n ∈ free) (scope : Scoped free rest)
    (fresh : occurs v t = false) :
    (free.erase v).length < free.length ∧ Scoped (free.erase v) (propagate v t rest) := by
  constructor
  · have positive := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem]
    omega
  · intro x used
    rw [propagated_work] at used
    obtain ⟨token, appears, introduced⟩ := List.mem_flatMap.mp used
    cases token with
    | none => simp [expand] at introduced
    | some y =>
      by_cases eq : v = y
      · have inT : some x ∈ tokens t := by simpa [expand, eq] using introduced
        have different : x ≠ v := by
          intro equal
          have found : occurs v t = true := (token_occurs v t).mpr (equal ▸ inT)
          simp [fresh] at found
        exact (List.mem_erase_of_ne different).mpr (inType x inT)
      · have same : x = y := by simpa [expand, eq, tokens] using introduced
        subst x
        exact (List.mem_erase_of_ne (Ne.symm eq)).mpr (scope y appears)

-- spec: core.check.trait
private theorem scoped_head (free : List Nat) (p q : Pattern) (rest : Equations)
    (all : Scoped free ((p, q) :: rest)) :
    (∀ n, some n ∈ tokens p → n ∈ free) ∧
    (∀ n, some n ∈ tokens q → n ∈ free) ∧ Scoped free rest := by
  exact ⟨fun n m => all n (by simp [work, m]), fun n m => all n (by simp [work, m]),
    fun n m => all n (by simp [work, m])⟩

-- spec: core.check.trait
private def Decreases (free : List Nat) (before : Equations) : Reduction → Prop
  | .stop _ => True
  | .simplify next => (work next).length < (work before).length ∧ Scoped free next
  | .bindVar v next => (free.erase v).length < free.length ∧ Scoped (free.erase v) next

-- spec: core.check.trait
private theorem bind_decreases (free : List Nat) (before : Equations) (v : Nat) (t : Pattern)
    (rest : Equations) (mem : v ∈ free) (inType : ∀ n, some n ∈ tokens t → n ∈ free)
    (scope : Scoped free rest) : Decreases free before (bindVariable v t rest) := by
  cases seen : occurs v t with
  | false => simpa [bindVariable, seen, Decreases] using bind_scope v t rest free mem inType scope seen
  | true => simp [bindVariable, seen, Decreases]

-- spec: core.check.trait
private theorem decreasing (free : List Nat) (eqs : Equations) (scope : Scoped free eqs) :
    Decreases free eqs (reduce eqs) := by
  cases eqs with
  | nil => trivial
  | cons pair rest =>
    obtain ⟨p,q⟩ := pair
    obtain ⟨lp, rp, tail⟩ := scoped_head free p q rest scope
    cases p with
    | «variable» x =>
      have hx := lp x (by simp [tokens])
      cases q with
      | «variable» y =>
        by_cases h : x = y
        · rw [reduce, ite_eq_left h]
          exact ⟨by simp [work, tokens] <;> omega, tail⟩
        · rw [reduce, ite_eq_right h]
          exact bind_decreases free _ x _ rest hx rp tail
      | node g ys => exact bind_decreases free _ x _ rest hx rp tail
    | node f xs =>
      cases q with
      | «variable» y =>
        exact bind_decreases free _ y _ rest (rp y (by simp [tokens])) lp tail
      | node g ys =>
        by_cases h : f = g ∧ xs.length = ys.length
        · rw [reduce, ite_eq_left h]
          have pairs := zip_work xs ys h.2
          constructor
          · have sizes := pairs.length_eq
            simp only [List.length_append] at sizes
            simp only [work_append, work, tokens, List.length_append, List.length_cons]
            omega
          · intro n use
            rw [work_append, List.mem_append] at use
            rcases use with pair | later
            · rcases List.mem_append.mp (pairs.mem_iff.mp pair) with left | right
              · exact lp n (by simp [tokens, left])
              · exact rp n (by simp [tokens, right])
            · exact tail n later
        · simp [reduce, h, Decreases]

-- spec: core.check.trait
private theorem decides_scoped (free : List Nat) (eqs : Equations) (scope : Scoped free eqs) :
    ∃ b, solve? eqs = some b ∧ (Feasible eqs ↔ b = true) := by
  have meaning := transition eqs
  have progress := decreasing free eqs scope
  rw [solve?.eq_def]
  cases step : reduce eqs with
  | stop answer =>
    rw [step] at meaning
    exact ⟨answer, rfl, meaning⟩
  | simplify next =>
    rw [step] at meaning progress
    obtain ⟨smaller, inScope⟩ := progress
    obtain ⟨v, ok, exactness⟩ := decides_scoped free next inScope
    exact ⟨v, ok, meaning.trans exactness⟩
  | bindVar v next =>
    rw [step] at meaning progress
    obtain ⟨fewer, inScope⟩ := progress
    obtain ⟨b, ok, exactness⟩ := decides_scoped (free.erase v) next inScope
    exact ⟨b, ok, meaning.trans exactness⟩
termination_by (free.length, (work eqs).length)
decreasing_by
  all_goals first | apply Prod.Lex.right; assumption | apply Prod.Lex.left; assumption

/-- The unifier terminates on every finite equation list. The initial
supply may contain repeated names. No runtime depth limit is assumed. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem decides (eqs : Equations) : ∃ b, solve? eqs = some b ∧ (Feasible eqs ↔ b = true) :=
  decides_scoped ((work eqs).filterMap id) eqs fun n m =>
    List.mem_filterMap.mpr ⟨some n, m, rfl⟩

-- spec: core.check.trait gen.impl.no-specialization
theorem solved (eqs : Equations) : solve eqs = true ↔ Feasible eqs := by
  obtain ⟨b, result, exactness⟩ := decides eqs
  simpa [solve, result] using exactness.symm

/-- Both outcomes of the actual structural overlap test are determined by
the existence of independent finite-tree substitutions for the two heads. -/
-- spec: gen.impl.coherence gen.impl.no-specialization core.check.trait
theorem overlap_iff (left right : List Pattern) :
    overlap left right = true ↔ Common left right := by
  rw [renamed]
  simp [overlap, solved, Feasible]

open Reference.Types in
/-- The actual report is exact on all the heads returned by extraction,
including unused heads, repeated variables and arbitrarily nested types. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem source_reports (w : World) (loc : Nat × Nat) :
    loc ∈ (coherenceErrors w).1.toList ↔
      ∃ entry ∈ (implementationHeads w).1.toList.zipIdx,
        (∃ g ∈ (implementationHeads w).1.toList.take entry.2,
          g.traitId = entry.1.traitId ∧ Common g.parts entry.1.parts) ∧
        (entry.1.file, entry.1.node) = loc := by
  simpa only [overlap_iff] using NoSpecialization.source w loc


open Proverb.Generics

/-- Independent registration judgment. Each new head must be structural and
have no common instance with any earlier head of its trait. The witness keeps
declaration occurrences, so repeated declarations cannot be collapsed. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
def Registry (previous : List RegisteredHead) : List Proverb.ImplDecl → Prop
  | [] => True
  | d :: ds => ∃ h, head d = some h ∧
    (∀ entry ∈ previous, entry.1 = d.application.name → ¬ Common entry.2.2 h) ∧
    Registry (previous ++ [(d.application.name, d.name, h)]) ds

-- spec: gen.impl.coherence gen.impl.no-specialization
private theorem clear (previous : List RegisteredHead) (traitName : String) (h : List Pattern) :
    (previous.find? fun old => old.1 == traitName && overlap old.2.2 h) = none ↔
      ∀ entry ∈ previous, entry.1 = traitName → ¬ Common entry.2.2 h := by
  simp [List.find?_eq_none, overlap_iff, and_imp]

-- spec: gen.impl.coherence gen.impl.no-specialization
theorem register (previous : List RegisteredHead) (impls : List Proverb.ImplDecl) :
    checkRegistry previous impls = .ok () ↔ Registry previous impls := by
  induction impls generalizing previous with
  | nil => simp [checkRegistry, Registry]
  | cons d ds ih =>
    cases structural : head d with
    | none => simp [checkRegistry, Registry, structural]
    | some h =>
      cases hit : previous.find? (fun old => old.1 == d.application.name && overlap old.2.2 h) with
      | none =>
        have apart := (clear previous d.application.name h).mp hit
        simp [checkRegistry, Registry, structural, hit, ih]
        intro _ a b ps mem eq
        exact apart (a,b,ps) mem eq
      | some old =>
        have conflict : ¬ (∀ entry ∈ previous, entry.1 = d.application.name → ¬ Common entry.2.2 h) := by
          intro apart
          have miss := (clear previous d.application.name h).mpr apart
          rw [hit] at miss
          contradiction
        simp [checkRegistry, Registry, structural, hit]
        intro all _
        apply conflict
        rintro ⟨a,b,ps⟩ mem eq
        exact all a b ps mem eq

/-- The first earlier conflicting declaration is named, even if an
arbitrary suffix contains more conflicts. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem first_clash (before after : List RegisteredHead) (old : RegisteredHead)
    (d : Proverb.ImplDecl) (ds : List Proverb.ImplDecl) (h : List Pattern)
    (structural : head d = some h)
    (earlier : ∀ e ∈ before, e.1 = d.application.name → ¬ Common e.2.2 h)
    (traitEq : old.1 = d.application.name) (overlaps : Common old.2.2 h) :
    checkRegistry (before ++ old :: after) (d :: ds) =
      .error s!"{d.name}: implementation overlaps {old.2.1}" := by
  have miss := (clear before d.application.name h).mpr earlier
  have hit := (overlap_iff old.2.2 h).mpr overlaps
  simp [checkRegistry, structural, List.find?_append, miss, traitEq, hit]

/-- The generic component builder uses this check on its complete registry. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem coherent_iff (impls : List Proverb.ImplDecl) : coherent impls = .ok () ↔ Registry [] impls :=
  register [] impls

-- spec: gen.impl.coherence gen.impl.no-specialization
def registryStage : Stage (List Proverb.ImplDecl) Unit Unit :=
  Stage.ofDecision coherent (fun impls _ => Registry [] impls)
    (fun impls u => by cases u; exact coherent_iff impls)


/-- Every successful source query receives a registry that satisfies the
judgment, including declarations the query itself never selects. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem query_registry (w : Reference.Types.World) (types : List Reference.Types.Ty)
    (scope : Reference.Types.TyScope) (declared required : Array Reference.Types.TraitApplication)
    (omitDeclared : Bool) (out : Reference.Types.Queries.QueryComponent)
    (ok : Reference.Types.Queries.build w types scope declared required omitDeclared = .ok out) :
    Registry [] out.1.impls := by
  unfold Reference.Types.Queries.build at ok
  obtain ⟨result, _, tail⟩ := (bind_ok _ _ _).mp ok
  obtain ⟨_, checked, returned⟩ := (bind_ok _ _ _).mp tail
  have same : result = out := Except.ok.inj returned
  subst out
  unfold Reference.Types.Queries.checkComponent at checked
  obtain ⟨u, registered, _⟩ := (bind_ok _ _ _).mp checked
  cases u
  exact (coherent_iff result.1.impls).mp registered

end Reference.Validity.HeadUnification

