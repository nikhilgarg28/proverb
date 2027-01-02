import Proverb.CoreSpec.Kernel

/-!
A conservative classifier for structural representation proofs. The unit
of preservation for a type without a decomposition theorem is its entire
typed value, including every zero-sized duty. Keep those slots ordered.
The recording can be more restrictive than Held (a pointer, for example,
also preserves its type and provenance). This never authorizes a load.
-/
namespace Proverb.CoreSpec.Kernel.Protection

/-- An independent account of duties. A full value of an opaque type
may carry *any* finite sequence, including several equal duties and
occurrences with no stake. The slot index distinguishes equal fields.
Rejecting a type is always safe. -/
def duties {α : Type} (atSlot : Nat → Ty → List α) (i : Nat) : Ty → List α
  | .int .. | .bool | .char | .float .. | .logical (.ty _) _ | .tuple [] _ => []
  | t => atSlot i t

def held {α : Type} (atSlot : Nat → Ty → List α) (i : Nat) : List Field → List α
  | [] => []
  | (_, t) :: fs => duties atSlot i t ++ held atSlot (i+1) fs

private theorem leaf {α : Type} (f : Nat → Ty → List α) (i : Nat) (t : Ty)
    (ok : treatment t ≠ .refuse) :
    duties f i t = if treatment t = .intact then f i t else [] := by
  cases t <;> try rfl
  case tuple ts ps => cases ts <;> rfl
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

theorem shield (d : StructDecl) (pair : Bool)
    (h : d.linear = true ∨ d.drop ≠ none ∨ d.phantom = true ∨ d.plain = false ∨ d.cAbi = true) :
    opens d pair = false := by
  rcases h with h | h | h | h | h <;> simp [opens, h]

theorem record_complete {α : Type} (f : Nat → Ty → List α)
    (P : Program) (m : Option String) (t peer : Ty) (plan : List (Nat × Ty))
    (h : record P m t peer = some plan) :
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

/-- The executable byte calculation is partial. State its equations at the
chosen arguments explicitly. The slot, array and record laws for logical
layouts are Layout.Same in PR 1178. No pointer marker is equated here. -/
structure FieldLayouts (P : Program) (dim : Ty → Nat × Nat) where
  slot : ∀ a b, slotField P a b = true → dim a = dim b
  nested : ∀ a b, linked P a b = true → dim a = dim b
  array : ∀ i, ∃ n : Nat, ∀ t, dim (.array t i) =
    (n * (dim t).1, if n * (dim t).1 == 0 then 1 else (dim t).2)

theorem partial_extent {P : Program} {dim : Ty → Nat × Nat} (h : FieldLayouts P dim)
    (fuel : Nat) (a b : Ty) (ok : partialField P fuel a b = true) : dim a = dim b := by
  induction fuel generalizing a b with
  | zero => simp [partialField] at ok
  | succ n ih =>
    simp only [partialField] at ok
    split at ok
    · rename_i t i u j
      obtain ⟨len,child⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_,eqn⟩ := h.array i
      have ij : i = j := by simpa using len
      subst j
      rw [eqn, eqn, ih t u child]
    · rcases Bool.or_eq_true_iff.mp ok with s | l
      · exact h.slot _ _ s
      · exact h.nested _ _ l

/-- Place every field at the next aligned offset. Keep offsets even for
fields without bytes. The declaration raises alignment only for a nonempty
record, as in Storage.bytesOf. -/
def placement (declared : Nat) (fields : List (Nat × Nat)) : Nat × Nat × List Nat :=
  let (size,align,offsets) := fields.foldl (fun (size,align,offsets) (s,a) =>
    let start := Storage.alignUp size a
    (start + s, max align a, start :: offsets)) (0,1,[])
  let finalAlign := if size == 0 then align else max declared align
  (Storage.alignUp size finalAlign, finalAlign, offsets.reverse)

theorem partial_layout {P : Program} {dim : Ty → Nat × Nat} (h : FieldLayouts P dim)
    (declared : Nat) (pairs : List (Ty × Ty))
    (ok : ∀ p ∈ pairs, partialField P 64 p.1 p.2 = true) :
    placement declared (pairs.map fun p => dim p.1) =
      placement declared (pairs.map fun p => dim p.2) := by
  apply congrArg (placement declared)
  exact List.map_congr_left fun p hp => partial_extent h _ _ _ (ok p hp)

private def extent (x : Nat × Nat × List Nat) := (x.1,x.2.1)

/-- Apply the placement calculation at any common substitution. The two
equations say how the opaque executable lays out each endpoint separately.
The child premises concern only the fields, before the parent is placed. -/
theorem partial_bytes {P : Program} {dim : Ty → Nat × Nat} (h : FieldLayouts P dim)
    (a b : Ty) (declared : Nat) (pairs : List (Ty × Ty))
    (ok : ∀ p ∈ pairs, partialField P 64 p.1 p.2 = true)
    (left : Storage.bytesOf P a = .ok (extent (placement declared (pairs.map fun p => dim p.1))))
    (right : Storage.bytesOf P b = .ok (extent (placement declared (pairs.map fun p => dim p.2)))) :
    Storage.bytesOf P a = Storage.bytesOf P b := by
  rw [left, right, partial_layout h declared pairs ok]

end Proverb.CoreSpec.Kernel.Protection
