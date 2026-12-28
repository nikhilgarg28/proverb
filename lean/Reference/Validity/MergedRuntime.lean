import Reference.Validity.MergedOperand

/-! Slots record an address and the type of the part. The backend
interface marks each surviving pointer as potentially aliasing. The
Phantom predicate is on specialized leaf types and has no access to
address equality. -/
namespace Reference.Validity.MergedRuntime
open PermissionType PermissionParts BorrowCall BorrowParts MergedOperand

-- spec: perm.merged
abbrev Slot := Nat × Nat

-- spec: perm.merged
inductive Pointer where
  | mayAlias (addr : Nat)
  | distinct (addr : Nat)

-- spec: perm.merged erase.phantom
inductive Pass (phantom : Nat → Bool) : List Slot → List Pointer → Prop where
  | nil : Pass phantom [] []
  | skip : phantom k = true → Pass phantom xs ps → Pass phantom ((a,k)::xs) ps
  | keep : phantom k = false → Pass phantom xs ps →
      Pass phantom ((a,k)::xs) (.mayAlias a :: ps)

-- spec: perm.merged erase.phantom
def lower (phantom : Nat → Bool) (xs : List Slot) :=
  xs.filterMap (fun x => if phantom x.2 then none else some (Pointer.mayAlias x.1))

-- spec: perm.merged erase.phantom
theorem lowered (f : Nat → Bool) (xs : List Slot) (ps : List Pointer) :
    lower f xs = ps ↔ Pass f xs ps := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rcases x with ⟨a,k⟩
      cases h : f k with
      | false => simpa [lower,h] using Pass.keep (a := a) h ih
      | true => simpa [lower,h] using Pass.skip (a := a) h ih
  · intro h; induction h with
    | nil => rfl
    | skip e _ ih | keep e _ ih => simp [lower,e,← ih]

-- spec: perm.merged erase.phantom
def stage (f : Nat → Bool) : Stage (List Slot) (List Pointer) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (lower f xs)) (Pass f)
    (fun xs ps => by rw [Except.ok.injEq,lowered])

-- spec: perm.merged
theorem no_promise (h : Pass f xs ps) (p : Pointer) (m : p ∈ ps) :
    ∃ a, p = .mayAlias a := by
  rw [← lowered] at h
  subst ps
  obtain ⟨x,_,e⟩ := List.mem_filterMap.mp m
  split at e
  · cases e
  · cases e; exact ⟨_,rfl⟩

-- spec: perm.merged erase.phantom
theorem count (h : Pass f xs ps) :
    ps.length = ((xs.map Prod.snd).filter (fun k => !f k)).length := by
  induction h with
  | nil => rfl
  | keep e _ ih | skip e _ ih => simp [e,ih]

-- spec: perm.merged
theorem live (xs : List Slot) : lower (fun _ => false) xs =
    xs.map (fun x => Pointer.mayAlias x.1) := by
  induction xs <;> simp_all [lower]

-- spec: perm.merged
def written (addr : MergedPlace.Path → Nat) (v : Value) : List Slot :=
  v.slots.map (fun x => (addr x.1,x.2))

-- spec: perm.merged
def implicitSlots (addr : Nat → Nat) (xs : List Argument) : List Slot :=
  xs.map (fun x => (addr (BorrowReserve.place x.2),x.1.key))

-- spec: perm.merged
theorem explicit_keys (ok : Built x) (addr : MergedPlace.Path → Nat) :
    (written addr x.2).map Prod.snd = parts x.1.2 := by
  rw [written,List.map_map]; exact layout ok

-- spec: perm.merged
theorem omitted_keys (ok : (call c).check (requests i k t) = .ok xs) (addr : Nat → Nat) :
    (implicitSlots addr xs).map Prod.snd = parts t := by
  rw [implicitSlots,List.map_map]; exact entry_keys ok

-- spec: perm.merged erase.phantom
theorem same_arity (ok : Built x) (hit : (call c).check (requests i x.1.1 x.1.2) = .ok xs)
    (a : MergedPlace.Path → Nat) (b : Nat → Nat)
    (p : Pass f (written a x.2) ps) (q : Pass f (implicitSlots b xs) qs) :
    ps.length = qs.length := by
  rw [count p,count q,explicit_keys ok,omitted_keys hit]

-- spec: perm.merged erase.phantom
theorem ordered (f : Nat → Bool) (xs ys : List Slot) :
    lower f (xs ++ ys) = lower f xs ++ lower f ys := by simp [lower]

-- spec: perm.merged
theorem left_first (f : Nat → Bool) (addr : MergedPlace.Path → Nat) (x y : Value) :
    lower f (written addr (join x y)) =
      lower f (written addr x) ++ lower f (written addr y) := by
  rw [written,join,List.map_append,ordered]; rfl

-- spec: perm.merged
theorem projected (addr : MergedPlace.Path → Nat) (p : MergedPlace.Path) (a b : Ty) :
    written addr (whole (.merged a b) p) =
      written addr (whole a (p ++ [.side .left])) ++
      written addr (whole b (p ++ [.side .right])) := by
  simp [written,whole,expand,combine,under,Function.comp_def]

-- spec: perm.merged
theorem implicit_order (ok : (call c).check (requests i k (.merged a b)) = .ok xs)
    (addr : Nat → Nat) (f : Nat → Bool) :
    ∃ l r, (implicitSlots addr xs = l ++ r) ∧ l.map Prod.snd = parts a ∧
      r.map Prod.snd = parts b ∧
      lower f (implicitSlots addr xs) = lower f l ++ lower f r := by
  have eq := omitted_keys ok addr
  rw [parts] at eq
  let slots := implicitSlots addr xs
  let n := (parts a).length
  refine ⟨slots.take n,slots.drop n,(List.take_append_drop n slots).symm,?_,?_,?_⟩
  · rw [List.map_take,eq]; simp [n]
  · rw [List.map_drop,eq]; simp [n]
  · exact (congrArg (lower f) (List.take_append_drop n slots).symm).trans (ordered ..)

-- spec: perm.merged erase.phantom
theorem no_parts (ok : Built x) (emptySide : Empty x.1.2)
    (f : Nat → Bool) (addr : MergedPlace.Path → Nat) :
    lower f (written addr x.2) = [] := by
  have e := (explicit_keys ok addr).trans ((empty _).mpr emptySide)
  rw [List.map_eq_nil_iff] at e
  rw [e]; rfl

-- spec: perm.merged
theorem duplicate (alive : f k = false) (a : Nat) :
    lower f [(a,k),(a,k)] = [.mayAlias a,.mayAlias a] := by simp [lower,alive]

end Reference.Validity.MergedRuntime
