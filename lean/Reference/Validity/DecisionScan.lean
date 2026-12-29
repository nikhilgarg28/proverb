import Reference.Validity.DecisionForm

/-! Each source site is checked with its own facts. A proof missing
at an ordinary read or call differs from absence of a decision method.
The successful plan retains the source tree and the selections in
source order. Diagnostic site choice follows that order here. -/
namespace Reference.Validity.DecisionScan
open DecisionAtom DecisionForm

-- spec: logic.decide.forms logic.facts.flow
structure Site where
  context : Context
  required : List Nat

-- spec: logic.decide.forms logic.facts.flow
abbrev Resolve := Nat → Scope → Site

-- spec: logic.decide.forms logic.decide.decider
inductive Error where
  | P0325 (site : Nat)
  | P0312 (site : Nat)
  deriving DecidableEq

-- spec: logic.decide.forms logic.decide.fn
def needs (site : Site) : Atom → List Nat
  | .application (some s) => s.needs ++ site.required
  | _ => site.required

variable (resolve : Resolve)

-- spec: logic.decide.forms logic.facts.flow
def Ready (q : Request) :=
  let info := resolve q.site q.scope
  DecisionCall.Has info.context.facts.need info.required ∧
    match q.atom with
    | .application (some s) => DecisionCall.Has info.context.facts.need s.needs
    | _ => True

-- spec: logic.decide.forms
def Uses (q : Request) (out : Selection) :=
  Ready resolve q ∧ Applicable (resolve q.site q.scope).context q.atom out

-- spec: logic.decide.forms logic.decide.decider
def Fault (q : Request) : Error → Prop
  | .P0312 i => i = q.site ∧ ¬ Ready resolve q
  | .P0325 i => i = q.site ∧ Ready resolve q ∧
      ¬ ∃ out, Applicable (resolve q.site q.scope).context q.atom out

-- spec: logic.decide.forms logic.decide.decider
def solve (q : Request) : Except Error Selection :=
  let info := resolve q.site q.scope
  if (needs info q.atom).all info.context.facts.need then
    match select info.context q.atom with
    | none => .error (.P0325 q.site)
    | some out => .ok out
  else .error (.P0312 q.site)

-- spec: logic.decide.forms logic.facts.flow
theorem ready (q : Request) :
    (needs (resolve q.site q.scope) q.atom).all (resolve q.site q.scope).context.facts.need =
      true ↔ Ready resolve q := by
  rw [List.all_eq_true]
  unfold Ready
  cases h : q.atom with
  | application sig =>
    cases sig <;> simp [needs, DecisionCall.Has, or_imp, forall_and, and_comm]
  | _ => simp [needs, DecisionCall.Has]

-- spec: logic.decide.forms logic.facts.flow
theorem solved (q : Request) (out : Selection) : solve resolve q = .ok out ↔ Uses resolve q out := by
  simp only [solve,Uses,← ready,← selected]
  split
  · rename_i yes
    cases select (resolve q.site q.scope).context q.atom <;> simp only [yes] <;> simp
  · rename_i no; simp only [no] <;> simp

-- spec: logic.decide.forms logic.decide.decider
theorem fault (q : Request) (err : Error) : solve resolve q = .error err ↔ Fault resolve q err := by
  cases err <;> simp only [solve,Fault,← ready,← absent]
  all_goals
    split
    · rename_i yes
      cases select (resolve q.site q.scope).context q.atom <;> simp only [yes] <;> simp <;> exact eq_comm
    · rename_i no; simp only [no] <;> simp <;> exact eq_comm

-- spec: logic.decide.forms
inductive Plan : List Request → List Selection → Prop where
  | empty : Plan [] []
  | cons : Uses resolve q op → Plan qs ops → Plan (q :: qs) (op :: ops)

-- spec: logic.decide.forms logic.decide.decider
inductive Rejects : List Request → Error → Prop where
  | here : Fault resolve q e → Rejects (q :: qs) e
  | later : Uses resolve q op → Rejects qs e → Rejects (q :: qs) e

-- spec: logic.decide.forms logic.decide.decider
def scan : List Request → Except Error (List Selection)
  | [] => .ok []
  | q :: qs =>
    match solve resolve q with
    | .error e => .error e
    | .ok op => (scan qs).map (op :: ·)

-- spec: logic.decide.forms
theorem planned (qs : List Request) (out : List Selection) :
    scan resolve qs = .ok out ↔ Plan resolve qs out := by
  constructor
  · induction qs generalizing out with
    | nil => intro h; cases h; exact .empty
    | cons q qs ih =>
      rw [scan]
      cases head : solve resolve q with
      | error => intro h; contradiction
      | ok op =>
        cases tail : scan resolve qs with
        | error => intro h; contradiction
        | ok => intro h; cases h; exact .cons ((solved ..).mp head) (ih _ tail)
  · intro h
    induction h with
    | empty => rfl
    | cons use _ ih => rw [scan,(solved ..).mpr use,ih]; rfl

-- spec: logic.decide.forms logic.decide.decider
theorem rejected (qs : List Request) (e : Error) :
    scan resolve qs = .error e ↔ Rejects resolve qs e := by
  constructor
  · induction qs with
    | nil => intro h; contradiction
    | cons q qs ih =>
      rw [scan]
      cases head : solve resolve q with
      | error => intro h; cases h; exact .here ((fault ..).mp head)
      | ok op =>
        cases tail : scan resolve qs with
        | error => intro h; cases h; exact .later ((solved ..).mp head) (ih tail)
        | ok => intro h; contradiction
  · intro h
    induction h with
    | here bad => rw [scan,(fault ..).mpr bad]
    | later use _ ih => rw [scan,(solved ..).mpr use,ih]; rfl

-- spec: logic.decide.forms
theorem complete (qs : List Request) :
    (∃ ops, Plan resolve qs ops) ↔ ∀ q ∈ qs, ∃ op, Uses resolve q op := by
  induction qs with
  | nil => exact ⟨fun _ _ mem => by contradiction,fun _ => ⟨_,.empty⟩⟩
  | cons q qs ih =>
    constructor
    · rintro ⟨_,plan⟩
      cases plan with
      | cons use _rest =>
        intro r mem
        rcases List.mem_cons.mp mem with rfl|member
        · exact ⟨_,use⟩
        · exact ih.mp ⟨_,_rest⟩ r member
    · intro all
      obtain ⟨_,use⟩ := all q (.head _)
      obtain ⟨_,rest⟩ := ih.mpr (fun r mem => all r (.tail _ mem))
      exact ⟨_,.cons use rest⟩

-- spec: logic.decide.forms logic.decide.decider
structure Program where
  source : Form
  decisions : List Selection

-- spec: logic.decide.forms logic.decide.decider
def compile (ctx : Scope) (f : Form) : Except Error Program :=
  (scan resolve (requests ctx f)).map (Program.mk f)

-- spec: logic.decide.forms logic.decide.decider
theorem compiled (ctx : Scope) (f : Form) (out : Program) :
    compile resolve ctx f = .ok out ↔
      out.source = f ∧ Plan resolve (requests ctx f) out.decisions := by
  cases out
  rw [compile,← planned]
  cases scan resolve (requests ctx f) <;> simp [Except.map,eq_comm]

-- spec: logic.decide.forms logic.decide.decider
theorem diagnostic (ctx : Scope) (f : Form) (e : Error) :
    compile resolve ctx f = .error e ↔ Rejects resolve (requests ctx f) e := by
  rw [compile,← rejected]
  cases scan resolve (requests ctx f) <;> simp [Except.map]

-- spec: logic.decide.forms logic.decide.decider
def stage (ctx : Scope) : Stage Form Program Error :=
  ⟨fun f out => out.source = f ∧ Plan resolve (requests ctx f) out.decisions,
   fun f => Rejects resolve (requests ctx f),compile resolve ctx,
   compiled resolve ctx,diagnostic resolve ctx⟩

-- spec: logic.decide.forms logic.facts.flow
theorem all_parts (ctx : Scope) (f : Form) :
    (∃ out, compile resolve ctx f = .ok out) ↔ Every (fun q => ∃ op, Uses resolve q op) ctx f := by
  rw [← DecisionForm.all,← complete]
  constructor
  · rintro ⟨out,ok⟩
    exact ⟨_,((compiled ..).mp ok).2⟩
  · rintro ⟨ops,plan⟩
    exact ⟨⟨f,ops⟩,(compiled ..).mpr ⟨rfl,plan⟩⟩

end Reference.Validity.DecisionScan
