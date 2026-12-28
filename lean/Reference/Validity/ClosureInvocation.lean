import Reference.Validity.ClosureEntries
import Reference.Validity.ContractLifetime

/-! Instantiate the ordinary contract with the specialized, ordered
entries of a closure. The caller supplies the same permission solver
and reservations as for a function. Omission of # is the empty named
subset. An invocation keeps the typed entries attached to the frame. -/
namespace Reference.Validity.ClosureInvocation
open ClosureEntries
open ClosureMethod (Entry)
open ContractList ContractRequest ContractFrame

-- spec: fn.closure.needs fn.contract.explicit.named
def signature (es : List Entry) : ContractColumns.Signature Kind :=
  es.map (fun x => (.exposed x.label,.permission x.need))

-- spec: fn.closure.needs
abbrev Arguments := Args Actual

variable {P V S O : Type}

-- spec: fn.closure.needs fn.contract.find
def call (c : Context P V) (args : Arguments) (y : Interface) :=
  (ContractCall.stage c .written (signature y.entries) .direct).check args

-- spec: fn.closure.needs fn.contract.find
def Supplies (c : Context P V) (args : Arguments) (y : Interface) (f : Frame P V) :=
  ∃ rows, ContractColumns.Binds (signature y.entries) args rows ∧
    Requests 0 rows f.entries ∧ Ready c f.entries f

-- spec: fn.closure.needs fn.contract.find
theorem supplied (c : Context P V) (args : Arguments) (y : Interface) (f : Frame P V) :
    call c args y = .ok f ↔ Supplies c args y f := ContractCall.called ..

-- spec: fn.closure.needs fn.contract.find
def stage (c : Context P V) (args : Arguments) :=
  Stage.ofDecision (call c args) (Supplies c args) (supplied c args)

-- spec: fn.closure.needs fn.contract.find
def pipeline (e : Env) (cs : List Nat) (c : Context P V) (args : Arguments) :=
  (ClosureEntries.stage e cs).thenDo (stage c args)

-- spec: fn.closure.needs fn.contract.find
theorem called (e : Env) (cs : List Nat) (c : Context P V) (args : Arguments)
    (xs : List Source) (f : Frame P V) :
    (pipeline e cs c args).check xs = .ok f ↔
      ∃ y, Valid e cs xs y ∧ Supplies c args y f := Stage.accepts ..

-- spec: fn.closure.needs fn.contract.unit
theorem positions (h : Supplies c args y f) : f.entries.length = y.entries.length := by
  rw [ContractCall.no_position_lost c (d := signature y.entries) (args := args) h,
    signature,List.length_map]

-- spec: fn.closure.needs fn.contract.unit
theorem routed_at (req : Requests i rows tasks) (pos : rows[n]? = some r) :
    ∃ t, tasks[n]? = some t ∧ Sends (i+n) r t := by
  induction req generalizing n with
  | done => cases pos
  | @next j x t xs ts head _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      cases pos; exact ⟨_,rfl,head⟩
    | succ n =>
      rw [show j+n.succ = j+1+n by omega]
      exact ih pos

-- spec: fn.closure.needs fn.contract.explicit.named fn.contract.unit
theorem bound (h : Supplies c args y f) (pos : y.entries[n]? = some e) :
    ∃ t a, f.entries[n]? = some t ∧ Routes n e.need a t := by
  obtain ⟨rows,b,req,_⟩ := h
  have eq := congrArg (fun xs => xs[n]?) b.1
  simp only [signature,List.getElem?_map,pos,Option.map_some] at eq
  cases row : rows[n]? with
  | none => rw [row] at eq; cases eq
  | some r =>
    obtain ⟨t,m,g⟩ := routed_at req row
    rw [Nat.zero_add] at g
    rw [row] at eq
    cases g with
    | proof => cases eq
    | permission ok => cases eq; exact ⟨_,_,m,ok⟩

-- spec: fn.closure.needs fn.contract.modes
theorem live {body : ContractLifetime.Body P V S O} {f : Frame P V}
    (h : Supplies c args y f) (pos : y.entries[n]? = some e)
    (path : Steps (ContractLifetime.Step body) (.live f s) dst) :
    (∃ t a u, dst = .live f u ∧ f.entries[n]? = some t ∧ Routes n e.need a t) ∨
    ∃ o, dst = .returned o := by
  obtain ⟨t,a,m,g⟩ := bound h pos
  rcases ContractLifetime.persists path with ⟨u,rfl⟩ | final
  · exact .inl ⟨t,a,u,rfl,m,g⟩
  · exact .inr final

end Reference.Validity.ClosureInvocation
