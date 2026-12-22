/-
Structural accounting for PlaceMut (RFC 0082, D166). This is the
interpretation of a declaration walk, before imposing the record's
dependent field equations. Thus the frame lemmas also hold for any
subset of snapshots satisfying those equations.
-/
import Proverb.Machine.HeapOps

namespace Proverb.Machine.PlaceFrame
open Charter

/-- One entry per direct, live Holding field. Its index is evaluated at
the current field values, even if the index depends on erased data. -/
abbrev Claim (F : Family) := Sigma F.S

/-- A record groups its indices, erased fields, direct claims and remaining
fields. Only the active alternative of a sum contributes fields. A Snap
of an owner belongs in the erased data, never among the direct claims.
R, I and G are the runtime, index and erased field domains, respectively. -/
inductive Fields (F : Family) (R I G : Type _) where
  | scalar (value : R)
  | pair (left right : Fields F R I G)
  | variant (tag : Nat) (payload : Fields F R I G)
  | record (indices : I) (erased : Option G) (direct : List (Claim F))
      (rest : Fields F R I G)

variable {F : Family} {R I G : Type _}

/-- A frame still records the position and issuer of every claim. -/
def mask (c : Nat) (x : Claim F) : Claim F :=
  if x.1 = c then ⟨x.1, empty⟩ else x

def frame (c : Nat) : Fields F R I G → Fields F R I G
  | .scalar v => .scalar v
  | .pair l r => .pair (frame c l) (frame c r)
  | .variant tag p => .variant tag (frame c p)
  | .record i g xs r =>
    .record i (if xs.any (fun x => x.1 == c) then none else g)
      (xs.map (mask c)) (frame c r)

def stakes : Fields F R I G → Holding F
  | .scalar _ => empty
  | .pair l r => join (stakes l) (stakes r)
  | .variant _ p => stakes p
  | .record _ _ xs r => join (big xs fun x => Holding.single x.1 x.2) (stakes r)

/-- Runtime projection retains discriminants as well as actual data. -/
def runtime : Fields F R I G → Fields F R I G
  | .scalar v => .scalar v
  | .pair l r => .pair (runtime l) (runtime r)
  | .variant tag p => .variant tag (runtime p)
  | .record i _ _ r => .record i none [] (runtime r)

theorem runtime_frame (c : Nat) (p : Fields F R I G) :
    runtime (frame c p) = runtime p := by
  induction p <;> simp_all [runtime, frame]

theorem foreign_direct (xs : List (Claim F)) {c d : Nat} (ne : d ≠ c) :
    (big (xs.map (mask c)) fun x => Holding.single (F := F) x.1 x.2) d =
    (big xs fun x => Holding.single (F := F) x.1 x.2) d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, big_cons, Holding.join_apply, ih]
    by_cases h : x.1 = c
    · simp [mask, h, Holding.single, Ne.symm ne]
    · rw [mask, ite_eq_right h]

theorem foreign_frame (p : Fields F R I G) {c d : Nat} (ne : d ≠ c) :
    stakes (frame c p) d = stakes p d := by
  induction p <;> simp_all only [frame, stakes, Holding.join_apply, foreign_direct _ ne]

theorem frame_keeps {p q : Fields F R I G} {c : Nat} (h : frame c p = frame c q) :
    runtime p = runtime q ∧ ∀ d, d ≠ c → stakes p d = stakes q d := by
  constructor
  · rw [← runtime_frame c p, h, runtime_frame]
  · intro d ne
    rw [← foreign_frame p ne, h, foreign_frame _ ne]

/-- The caller supplies the load and replacement laws at the computed
stake and one equality on frames. Preservation of foreign holdings is
derived, including those nested inside other records and sums. -/
def checked {S : Setting} {c : Nat} {t : S.Vs.Ty} {a : Loc} {A P : Type}
    (fields : P → Fields S.F R I G)
    (ready : P → Prop) (value : ∀ p, ready p → S.Vs.V)
    (repr : A → S.Vs.V) (typed : ∀ v, S.Vs.hasTy (repr v) t)
    (set : P → A → P)
    (load : ∀ p h, reads S c t (stakes (fields p) c) a (value p h))
    (store : ∀ p v, ready p → writes S c t (stakes (fields p) c) a (repr v)
      (stakes (fields (set p v)) c))
    (full : ∀ p v, ready (set p v))
    (result : ∀ p v, value (set p v) (full p v) = repr v)
    (same : ∀ p v, frame c (fields (set p v)) = frame c (fields p)) :
    TypedPlaceMut S c t a A P where
  read := { stakes := fun p => stakes (fields p), ready, value, load_ok := load }
  repr := repr
  typed := typed
  set := set
  ready := full
  result := result
  frame p v := (frame_keeps (same p v)).2
  write := store

/-- Evidence about a nested place is erased. Its proposition can depend
on the old contents, so the setter must provide a new proof. No such
rule applies to a data field, even when that field is logical. -/
def withEvidence {S : Setting} {c : Nat} {t : S.Vs.Ty} {a : Loc} {A P : Type}
    (place : TypedPlaceMut S c t a A P) (valid : P → Prop)
    (restore : ∀ p : Subtype valid, ∀ x, valid (place.set p.val x)) :
    TypedPlaceMut S c t a A (Subtype valid) where
  read := {
    stakes := fun p => place.read.stakes p.val
    ready := fun p => place.read.ready p.val
    value := fun p => place.read.value p.val
    load_ok := fun p => place.read.load_ok p.val }
  repr := place.repr
  typed := place.typed
  set p x := ⟨place.set p.val x, restore p x⟩
  ready p := place.ready p.val
  result p := place.result p.val
  frame p := place.frame p.val
  write p := place.write p.val

/-- Box's initialized wrapper restores readiness at the updated slot. -/
def initialized {S : Setting} {c : Nat} {t : S.Vs.Ty} {a : Loc} {A P : Type}
    (place : TypedPlaceMut S c t a A P) :
    TypedPlaceMut S c t a A (Subtype place.read.ready) :=
  withEvidence place place.read.ready (fun p => place.ready p.val)

/-- A snapshot in an erased field alone carries no permission, even
if its type is itself a claim. -/
theorem snapshot_only (x : Claim F) :
    stakes (.record () (some x) [] (.scalar ())) = (empty : Holding F) := by
  simp [stakes, unit]

/-- In particular, changing a runtime field beside a claim is not
licensed by having the whole stake. -/
theorem reject_runtime {x y : R} (ne : x ≠ y) (i : I) (g g' : G) (c : Nat)
    (s s' : F.S c) :
    frame c (.record i (some g) [⟨c, s⟩] (.scalar x) : Fields F R I G) ≠
    frame c (.record i (some g') [⟨c, s'⟩] (.scalar y)) := by
  intro h
  exact ne (by simpa [runtime] using (frame_keeps h).1)

/-- Foreign claims remain individually indexed even if their total
happens to be unchanged (no cancellation assumption on Charter). -/
theorem reject_foreign {c d : Nat} (hd : d ≠ c) {x y : F.S d} (ne : x ≠ y)
    (s s' : F.S c) :
    frame c (.record () none [⟨c, s⟩, ⟨d, x⟩, ⟨d, y⟩] (.scalar ()) : Fields F Unit Unit Unit) ≠
    frame c (.record () none [⟨c, s'⟩, ⟨d, y⟩, ⟨d, x⟩] (.scalar ())) := by
  simp [frame, mask, hd, ne]

namespace Wrapped
variable {Vs : Values.{0}} {B : Nat → Type} [∀ n, Charter (B n)]
  (H : HeapParams Vs B) (t : Vs.Ty) (a : Loc) {A : Type} (repr : A → Vs.V)

/-- A wrapper with a runtime number, an active variant containing a
Grant and an independently indexed claim on another Corp. -/
structure Owner (A D : Type) where
  content : A
  number : Nat
  ticket : D

noncomputable def fields (p : Owner A (B 0)) : Fields (heapFamily Vs B) Nat Loc A :=
  .pair (.record a none [⟨1, p.ticket⟩] (.scalar p.number))
    (.variant 1 (.record a (some p.content)
      [⟨0, cellS t a PFrac.one (some (repr p.content))⟩] (.scalar 0)))

theorem heap_part (p : Owner A (B 0)) :
    stakes (fields t a repr p) 0 = cellS t a PFrac.one (some (repr p.content)) := by
  simp [fields, stakes, Holding.single, unit]
  exact unit_left _

theorem ticket_part (p : Owner A (B 0)) :
    stakes (fields t a repr p) 1 = p.ticket := by
  simp [fields, stakes, Holding.single, unit]
  exact unit _

noncomputable def place (ty : ∀ x, Vs.hasTy (repr x) t) :
    TypedPlaceMut (heapSetting H) 0 t a A (Owner A (B 0)) :=
  let grant := typedGrant H t a repr ty
  checked (fields t a repr) (fun p => grant.read.ready p.content)
    (fun p => grant.read.value p.content) repr ty (fun p x => { p with content := x })
    (by
      intro p h
      rw [heap_part]
      exact grant.read.load_ok p.content h)
    (by
      intro p x h
      rw [heap_part, heap_part]
      exact grant.write p.content x h)
    (fun p x => grant.ready p.content x)
    (fun p x => grant.result p.content x)
    (by intros; simp [frame, fields, mask])

/-- Write through the wrapper with an arbitrary live remainder. Only
the incoming value moves into memory. The old value comes out, and the
owner retains the exact ticket and runtime number. -/
theorem write (ty : ∀ x, Vs.hasTy (repr x) t) (p : Owner A (B 0)) (x : A)
    {w : World (heapSetting H)} (hw : Inv (heapSetting H) w)
    (o : Holding (heapFamily Vs B))
    (own : w.own = join (stakes (fields t a repr p))
      (join (H.gst (Vs.ghost (repr x))) o)) :
    (∃ m, Replace w.mem t a (repr x) (repr p.content) m) ∧
    ∀ old m, Replace w.mem t a (repr x) old m →
      old = repr p.content ∧
      Inv (heapSetting H) ⟨m, join (stakes (fields t a repr { p with content := x }))
        (join (H.gst (Vs.ghost old)) o)⟩ ∧
      observe m t a = some (repr x) :=
  via_write_typed hw (place H t a repr ty) p x rfl o own

end Wrapped
end Proverb.Machine.PlaceFrame
