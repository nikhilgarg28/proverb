import Reference.Validity.BorrowReserve

/-! One resolved contract channel. Explicit whole and group arguments
are preserved at their original positions. Omitted requests carry an
entry index and the path within that entry. A written position counts
toward numbering but contributes no omitted requests. -/
namespace Reference.Validity.BorrowBlock
open BorrowWritten BorrowReserve BorrowPaths BorrowSource BorrowCall

-- spec: perm.tuple.parts
abbrev Entry := Header × Option Written

-- spec: perm.tuple.parts
abbrev Given := Option (List Operand)

-- spec: perm.tuple.parts
inductive Accepts : Entry → Given → Prop where
  | implicitArg : Accepts (h,none) none
  | explicitArg : Lends h a xs → Accepts (h,some a) (some xs)

-- spec: perm.tuple.parts
def prepare : Entry → Except Unit Given
  | (_,none) => .ok none
  | (h,some a) => (lend h a).map some

-- spec: perm.tuple.parts
theorem prepared (e : Entry) (g : Given) : prepare e = .ok g ↔ Accepts e g := by
  constructor
  · rcases e with ⟨h,_|a⟩
    · intro ok; cases ok; exact .implicitArg
    · rw [prepare]
      cases eq : lend h a <;> intro ok <;> cases ok
      exact .explicitArg ((lent ..).mp eq)
  · intro ok
    cases ok with
    | implicitArg => rfl
    | explicitArg h => rw [prepare,(lent ..).mpr h]; rfl

-- spec: perm.tuple.parts
def remaining : Entry → Header
  | (h,none) => h
  | (h,some _) => (h.1,.tuple [])

-- spec: perm.tuple.parts
def omitted (es : List Entry) := block 0 (es.map remaining)

-- spec: perm.tuple.parts
theorem skip (i : Nat) (h : Header) (a : Written) (es : List Entry) :
    block i (((h,some a) :: es).map remaining) = block (i+1) (es.map remaining) := by
  simp [remaining,block,BorrowParts.requests,BorrowParts.expand,BorrowParts.fields]

-- spec: perm.tuple.parts
def places (gs : List Given) := (gs.filterMap id).flatten

-- spec: perm.tuple.parts
structure Frame where
  written : List Given
  found : List Argument

variable (loc : Nat → MergedPlace.Path) (c : Context)

-- spec: perm.tuple.parts fn.contract.find.choice
def lookup (gs : List Given) := call (protect ⟨loc,places gs⟩ c)

-- spec: perm.tuple.parts
def run (es : List Entry) : Except Unit Frame :=
  match es.mapM prepare with
  | .error _ => .error ()
  | .ok gs =>
    if check (places gs) then
      match (lookup loc c gs).check (omitted es) with
      | .ok xs => .ok ⟨gs,xs⟩
      | .error _ => .error ()
    else .error ()

-- spec: perm.tuple.parts
def Valid (es : List Entry) (out : Frame) :=
  Align Accepts es out.written ∧ (places out.written).Pairwise BorrowReserve.Apart ∧
    (lookup loc c out.written).valid (omitted es) out.found

-- spec: perm.tuple.parts
theorem valid (es : List Entry) (out : Frame) : run loc c es = .ok out ↔ Valid loc c es out := by
  rcases out with ⟨gs,xs⟩
  simp only [Valid,← aligned prepared,← BorrowReserve.checked,← Stage.accepts]
  constructor
  · rw [run]
    cases h : es.mapM prepare with
    | error => intro e; cases e
    | ok ys =>
      simp only
      split
      · rename_i good
        cases t : (lookup loc c ys).check (omitted es) <;> intro e <;> cases e
        exact ⟨rfl,good,t⟩
      · intro e; cases e
  · rintro ⟨mapped,ok,done⟩
    simp only [run,mapped,ok,↓reduceIte,done]

-- spec: perm.tuple.parts
def stage := Stage.ofDecision (run loc c) (Valid loc c) (valid loc c)

-- spec: perm.tuple.parts perm.merged fn.contract.find.choice
theorem exclusive (h : run loc c es = .ok out) :
    (places out.written).Pairwise BorrowReserve.Apart ∧
    out.found.Pairwise (fun x y => BorrowSafety.Clash x.2 y.2 → BorrowSafety.Reusable x.1 y.1) ∧
    ∀ x ∈ out.found, Clear ⟨loc,places out.written⟩ x.1.kind (place x.2) := by
  obtain ⟨_,ok,found⟩ := (valid ..).mp h
  have lookupOk := (Stage.accepts ..).mpr found
  exact ⟨ok,BorrowSafety.exclusive_call lookupOk,fun _ m => protected_call lookupOk m⟩

-- spec: perm.tuple.parts
theorem positions (h : run loc c es = .ok out) :
    out.written.length = es.length ∧ out.found.map Prod.fst = omitted es := by
  obtain ⟨align,unused,found⟩ := (valid ..).mp h
  refine ⟨?_,in_order ((Stage.accepts ..).mpr found)⟩
  clear h found unused
  generalize out.written = gs at *
  induction align <;> simp_all

end Reference.Validity.BorrowBlock
