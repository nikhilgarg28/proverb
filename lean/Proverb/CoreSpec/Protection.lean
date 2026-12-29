import Proverb.CoreSpec.Kernel

/-!
A conservative classifier for structural representation proofs. The unit
of preservation for a type without a decomposition theorem is its entire
typed value, including every zero-sized duty. Keep those slots ordered.
The recording can be more restrictive than Held (a pointer, for example,
also preserves its type and provenance). This never authorizes a load.
-/
namespace Proverb.CoreSpec.Kernel.Protection

abbrev Field := String × Ty

/-- No implicit decomposition of a nominal or abstract type. A logical
argument is erased data in the Core grammar. A runtime permission,
including one with only logical fields, has its own nominal type. -/
inductive Treatment where
  | data
  | pure
  | intact
  | refuse
  deriving DecidableEq

def treatment : Ty → Treatment
  | .int .. | .bool | .char | .float .. => .data
  | .logical (.ty _) _ => .pure
  | .ptr .. | .named .. | .param .. | .tuple .. | .array .. | .assoc .. => .intact
  | .never | .const .. | .any .. | .slice .. | .str | .fnPtr .. | .externFn ..
  | .logical .. => .refuse

/-- An independent account of duties. A full value of an opaque type
may carry *any* finite sequence, including several equal duties and
occurrences with no stake. The slot index distinguishes equal fields.
Rejecting a type is always safe. -/
def duties {α : Type} (atSlot : Nat → Ty → List α) (i : Nat) : Ty → List α
  | .int .. | .bool | .char | .float .. | .logical (.ty _) _ => []
  | t => atSlot i t

/-- The compiler's output indexes the original values. An empty
occurrence list is different from failure to classify. -/
def select (i : Nat) : List Field → Option (List (Nat × Ty))
  | [] => some []
  | (_, t) :: fs => do
    let rest ← select (i+1) fs
    match treatment t with
    | .refuse => none
    | .data | .pure => return rest
    | .intact => return (i,t) :: rest

def held {α : Type} (atSlot : Nat → Ty → List α) (i : Nat) : List Field → List α
  | [] => []
  | (_, t) :: fs => duties atSlot i t ++ held atSlot (i+1) fs

private theorem leaf {α : Type} (f : Nat → Ty → List α) (i : Nat) (t : Ty)
    (ok : treatment t ≠ .refuse) :
    duties f i t = if treatment t = .intact then f i t else [] := by
  cases t <;> try rfl
  case logical ty form => cases ty <;> simp_all [treatment, duties]
  all_goals simp [treatment] at ok

/-- No subset or set equality. The output replays the entire original
sequence in order, for every interpretation of an intact occurrence. -/
theorem complete {α : Type} (f : Nat → Ty → List α) (fs : List Field)
    (i : Nat) (plan : List (Nat × Ty)) (h : select i fs = some plan) :
    plan.flatMap (fun q => f q.1 q.2) = held f i fs := by
  induction fs generalizing i plan with
  | nil => simp [select] at h; subst plan; rfl
  | cons hd tl ih =>
    obtain ⟨name, t⟩ := hd
    cases e : select (i+1) tl with
    | none => simp [select, e] at h
    | some rest =>
      have r := ih _ _ e
      cases a : treatment t <;> simp [select, e, a] at h
      all_goals
        subst plan
        rw [held, leaf f i t (by simp [a])]
        simp [a, r]

/-- No caller supplied bit can open a nominal barrier. The fixed-layout
record rule also excludes sealed declarations outside their own scope.
An unknown representation is only eligible as an intact slot. -/
def opens (d : StructDecl) : Bool :=
  d.fixedLayout && !d.cAbi && d.plain && !d.linear && d.drop.isNone && !d.phantom

/-- Independently check the ordinary Core classification before a
field can be omitted. Opaque and unknown types never need this test. -/
def checkedLeaf (P : Program) (t : Ty) : Bool :=
  match treatment t with
  | .data | .pure => isCopy P t && isPlain P t
  | _ => true

def record (P : Program) (m : Option String) (t : Ty) : Option (List (Nat × Ty)) := do
  let .named name .. := t | none
  let d ← P.structs.find? (·.name == name)
  if opens d && !isSealedFrom P t m then
    let fs ← fieldsOf P t
    if fs.all (fun f => checkedLeaf P f.2) then select 0 fs else none
  else none

theorem shield (d : StructDecl)
    (h : d.linear = true ∨ d.drop ≠ none ∨ d.phantom = true ∨ d.plain = false ∨ d.cAbi = true) :
    opens d = false := by
  rcases h with h | h | h | h | h <;> simp [opens, h]

theorem record_complete {α : Type} (f : Nat → Ty → List α)
    (P : Program) (m : Option String) (t : Ty) (plan : List (Nat × Ty))
    (h : record P m t = some plan) :
    isSealedFrom P t m = false ∧
    ∃ d ∈ P.structs, d.linear = false ∧ d.drop = none ∧ d.phantom = false ∧ d.cAbi = false ∧
      ∃ fs, fieldsOf P t = some fs ∧ plan.flatMap (fun q => f q.1 q.2) = held f 0 fs := by
  unfold record at h
  cases t <;> try contradiction
  case named name args indices ev =>
    cases e : P.structs.find? (·.name == name) with
    | none => simp [e] at h
    | some d =>
      cases g : fieldsOf P (.named name args indices ev) with
      | none => simp [e, g] at h
      | some fs =>
        simp [e, g, opens] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨_,foreign⟩,_⟩,lin⟩,drop⟩,phantom⟩,access⟩,_,s⟩ := h
        exact ⟨access,d,List.mem_of_find?_eq_some e,lin,drop,phantom,foreign,fs,rfl,complete f _ _ _ s⟩

/-- Repeat a checked element proof. The count comes from typed metadata,
even for a zero-byte element. -/
theorem repeat_complete {α : Type} (f : Nat → Nat → Ty → List α)
    (fs : List Field) (plan : List (Nat × Ty)) (h : select 0 fs = some plan)
    (n : Nat) :
    (List.range n).flatMap (fun i => plan.flatMap (fun q => f i q.1 q.2)) =
    (List.range n).flatMap (fun i => held (f i) 0 fs) := by
  simp only [complete _ fs 0 plan h]


/-- For two complete ordered records no position is renumbered or
forgotten by changing field names. This includes repeated equal types. -/
theorem same_slots (i : Nat) (xs ys : List Field)
    (h : xs.map Prod.snd = ys.map Prod.snd) : select i xs = select i ys := by
  induction xs generalizing i ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨a,t⟩ := x
      obtain ⟨b,u⟩ := y
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, tail⟩ := h
      simp [select, ih _ _ tail]

theorem record_transfer {α : Type} (f : Nat → Ty → List α)
    (xs ys : List Field) (h : xs.map Prod.snd = ys.map Prod.snd)
    (plan : List (Nat × Ty)) (ok : select 0 xs = some plan) :
    held f 0 xs = held f 0 ys := by
  rw [← complete f xs _ plan ok, ← complete f ys _ plan ((same_slots 0 xs ys h).symm.trans ok)]

/-- Type agreement determines the placement of each field, gaps and the
trailing stride in the production layout calculation. -/
theorem same_layout (P : Program) (xs ys : List Field)
    (h : xs.map Prod.snd = ys.map Prod.snd) :
    Storage.bytesTuple P (xs.map Prod.snd) = Storage.bytesTuple P (ys.map Prod.snd) ∧
    ∀ n, Storage.bytesTuple P ((xs.map Prod.snd).take n) =
      Storage.bytesTuple P ((ys.map Prod.snd).take n) := by
  rw [h]
  exact ⟨rfl, fun _ => rfl⟩

end Proverb.CoreSpec.Kernel.Protection
