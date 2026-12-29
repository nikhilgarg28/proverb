import Reference.Validity.CaptureSyntax
import Reference.Validity.ClosurePrefix

/-! At expression start, before interpreting any capture. The bar
subgrammar returns a parameter list only for a complete header (including
the zero parameter form). Pattern and annotation IDs index intact subtrees.
Only the committed route can fail on the contents of the brackets. -/
namespace Reference.Validity.ClosureStart
open CaptureSyntax

-- spec: syntax.closure.needs syntax.capture.entry
structure Parameter where
  pattern : Nat
  annotation : Option Nat

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
structure Input where
  brackets : Option (List Raw)
  angles : Option (List Nat)
  bars : Option (List Parameter)
  result : Option Nat

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
inductive Route where
  | fallback
  | qualified
  | committed (captures : Option (List Raw)) (names : Option (List Nat))
      (params : List Parameter) (result : Option Nat)

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
inductive Reads : Input → Route → Prop where
  | angle : Reads ⟨none,some ns,b,r⟩ .qualified
  | incomplete : Reads ⟨cs,none,none,r⟩ .fallback
  | comparison : Reads ⟨some cs,some ns,none,r⟩ .fallback
  | ordinary : Reads ⟨cs,none,some ps,r⟩ (.committed cs none ps r)
  | generic : Reads ⟨some cs,some ns,some ps,r⟩ (.committed (some cs) (some ns) ps r)

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
def read : Input → Route
  | ⟨none,some _,_,_⟩ => .qualified
  | ⟨cs,ns,some ps,r⟩ => .committed cs ns ps r
  | _ => .fallback

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
theorem selected (x : Input) (r : Route) : read x = r ↔ Reads x r := by
  constructor
  · rintro rfl; rcases x with ⟨_|_,_|_,_|_,_⟩ <;> constructor
  · intro h; cases h with
    | @ordinary cs | @incomplete cs => cases cs <;> rfl
    | _ => rfl

-- spec: syntax.closure.needs syntax.capture.entry fn.closure.generics
def stage : Stage Input Route Unit :=
  Stage.ofDecision (fun x => Except.ok (ε := Unit) (read x)) Reads
    (fun x r => by rw [Except.ok.injEq,selected])

-- spec: syntax.capture.entry fn.closure.generics
theorem brackets (xs : List Raw) (ns : Option (List Nat)) (b : Option (List Parameter))
    (r : Option Nat) :
    read ⟨some xs,ns,b,r⟩ =
      match b with
      | some ps => .committed (some xs) ns ps r
      | none => .fallback := by cases b <;> rfl

-- spec: syntax.capture.entry fn.closure.generics
theorem same_prefix (cs : List Raw) (ns : List Nat) (ps : List Parameter)
    (r : Option Nat) (index : Raw → Nat) (alternative : Bool) :
    read ⟨some cs,some ns,some ps,r⟩ = .committed (some cs) (some ns) ps r ∧
    ClosurePrefix.read ⟨.brackets (cs.map index),.complete ns (ps.map Parameter.pattern),alternative⟩ =
      .closure (cs.map index) ns (ps.map Parameter.pattern) := ⟨rfl,rfl⟩

-- spec: syntax.closure.needs syntax.capture.entry
structure Header where
  captures : Option (List Entry)
  binders : Option (List Nat)
  parameters : List Parameter
  result : Option Nat

-- spec: syntax.closure.needs syntax.capture.entry
inductive Output where
  | fallback
  | qualified
  | closure (head : Header)

-- spec: syntax.closure.needs syntax.capture.entry
inductive Forms : Route → Output → Prop where
  | fallback : Forms .fallback .fallback
  | qualified : Forms .qualified .qualified
  | absent : Forms (.committed none ns ps r) (.closure ⟨none,ns,ps,r⟩)
  | written : Each Parses xs es →
      Forms (.committed (some xs) ns ps r) (.closure ⟨some es,ns,ps,r⟩)

-- spec: syntax.closure.needs syntax.capture.entry
def form : Route → Except Unit Output
  | .fallback => .ok .fallback
  | .qualified => .ok .qualified
  | .committed none ns ps r => .ok (.closure ⟨none,ns,ps,r⟩)
  | .committed (some xs) ns ps r =>
    (entries xs).map (fun es => .closure ⟨some es,ns,ps,r⟩)

-- spec: syntax.closure.needs syntax.capture.entry
theorem formed (x : Route) (y : Output) : form x = .ok y ↔ Forms x y := by
  constructor
  · cases x with
    | fallback | qualified => intro h; cases h; constructor
    | committed cs ns ps r =>
      cases cs with
      | none => intro h; cases h; constructor
      | some xs =>
        rw [form]; cases e : entries xs <;> intro h <;> cases h
        exact .written ((all_entries ..).mp e)
  · intro h; cases h with
    | written p => rw [form,(all_entries ..).mpr p]; rfl
    | _ => rfl

-- spec: syntax.closure.needs syntax.capture.entry
def contents := Stage.ofDecision form Forms formed

-- spec: syntax.closure.needs syntax.capture.entry
def pipeline := stage.thenDo contents

-- spec: syntax.closure.needs syntax.capture.entry
theorem written (xs : List Raw) (ns : Option (List Nat)) (ps : List Parameter)
    (r : Option Nat) (y : Output) :
    pipeline.check ⟨some xs,ns,some ps,r⟩ = .ok y ↔
    ∃ es, Each Parses xs es ∧ y = .closure ⟨some es,ns,ps,r⟩ := by
  rw [Stage.accepts]
  change (∃ z, Reads _ z ∧ Forms z y) ↔ _
  constructor
  · rintro ⟨_,p,q⟩; cases p <;> cases q <;> exact ⟨_,by assumption,rfl⟩
  · rintro ⟨es,p,rfl⟩; cases ns <;> exact ⟨_,by constructor,.written p⟩

-- spec: syntax.capture.entry
theorem committed_error (h : entries xs = .error ()) (ns : Option (List Nat))
    (ps : List Parameter) (r : Option Nat) :
    pipeline.check ⟨some xs,ns,some ps,r⟩ = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨.committed (some xs) ns ps r,(selected ..).mp rfl,?_⟩
  rintro ⟨y,p⟩
  have q := (formed ..).mpr p
  rw [form,h] at q; cases q

end Reference.Validity.ClosureStart
