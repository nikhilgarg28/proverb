import Reference.Validity.ModeAdapter

/-! Allocator requirements are projections of a selected implementation.
A custom allocator supplies the two slots for its external dependencies.
Owning a backing allocator propagates its requirements, without adding
the backing allocator as a caller obligation. -/
namespace Reference.Validity.AllocatorNeeds
open ModePair BorrowPaths PermissionType ModeInvocation

-- spec: mem.alloc.needs
inductive Provider where
  | malloc
  | noPages
  | custom (uses defs : Slots)
  | arena (key : Nat) (backing : Provider)

-- spec: mem.alloc.needs
inductive Needs (f : MergedKind.Facts) : Provider → Pair → Prop where
  | malloc : Needs f .malloc empty
  | noPages : Needs f .noPages empty
  | custom : ModePair.Valid f defs m → m = required uses → Needs f (.custom uses defs) m
  | arena : Needs f b m → Needs f (.arena k b) m

-- spec: mem.alloc.needs
def project (f : MergedKind.Facts) : Provider → Except Unit Pair
  | .malloc | .noPages => .ok empty
  | .custom uses defs => implement f uses defs
  | .arena _ b => project f b

-- spec: mem.alloc.needs gen.trait.perm.modes
theorem projected (f : MergedKind.Facts) (a : Provider) (m : Pair) :
    project f a = .ok m ↔ Needs f a m := by
  constructor
  · induction a with
    | malloc | noPages => intro h; cases h; constructor
    | custom u d =>
      intro h
      obtain ⟨ok,eq⟩ := (implemented f u d m).mp h
      exact .custom ok eq
    | arena _ _ ih => exact fun h => .arena (ih h)
  · intro h; induction h with
    | malloc | noPages => rfl
    | custom v eq => exact (implemented ..).mpr ⟨v,eq⟩
    | arena _ ih => exact ih

-- spec: mem.alloc.needs
def stage (f : MergedKind.Facts) :=
  Stage.ofDecision (project f) (Needs f) (projected f)

-- spec: mem.alloc.needs
theorem owned (f : MergedKind.Facts) (keys : List Nat) (b : Provider) :
    project f (keys.foldr Provider.arena b) = project f b := by
  induction keys with
  | nil => rfl
  | cons k ks ih => rw [List.foldr_cons,project,ih]

-- spec: mem.alloc.needs
theorem permitted (h : Needs f a m) : PermittedPair f m := by
  induction h with
  | malloc | noPages => exact ⟨.tuple (by simp),.tuple (by simp)⟩
  | custom v _ => exact v.2
  | arena _ ih => exact ih

-- spec: mem.alloc.needs
inductive Operation where
  | alloc (heap : Ty)
  | free | reset | finish | finishIn

-- spec: mem.alloc.needs
inductive Borrows (m : Pair) : Operation → List Header → Prop where
  | alloc : Borrows m (.alloc h) [(.shared,h),(.shared,m.read),(.exclusive,m.write)]
  | free : Borrows m .free [(.shared,m.read),(.exclusive,m.write)]
  | reset : Borrows m .reset [(.shared,m.read),(.exclusive,m.write)]
  | finish : Borrows m .finish [(.shared,m.read),(.exclusive,m.write)]
  | finishIn : Borrows m .finishIn [(.shared,m.read),(.exclusive,m.write)]

-- spec: mem.alloc.needs
def borrow (m : Pair) : Operation → List Header
  | .alloc heap => (.shared,heap) :: headers m
  | _ => headers m

-- spec: mem.alloc.needs
theorem borrowed (m : Pair) (op : Operation) (hs : List Header) :
    borrow m op = hs ↔ Borrows m op hs := by
  constructor
  · rintro rfl; cases op <;> constructor
  · intro h; cases h <;> rfl

-- spec: mem.alloc.needs gen.trait.perm.modes
theorem methods (h : Needs f a m) (heap : Ty) :
    PermittedPair f m ∧
    ModeLibrary.check m (.allocator heap) ⟨some ModeLibrary.bounds,some ModeLibrary.bounds,
      [(.shared,.literal heap) :: ModeLibrary.entries,ModeLibrary.entries]⟩ =
      .ok [borrow m (.alloc heap),borrow m .free] :=
  ⟨permitted h,ModeLibrary.allocator m heap⟩

-- spec: mem.alloc.needs
def method (op : Operation) : Stage Pair (List Header) Unit :=
  Stage.ofDecision (fun m => Except.ok (ε := Unit) (borrow m op))
    (fun m => Borrows m op) (fun m hs => by rw [Except.ok.injEq,borrowed])

-- spec: mem.alloc.needs
def pipeline (f : MergedKind.Facts) (op : Operation) := (stage f).thenDo (method op)

-- spec: mem.alloc.needs
theorem through_arena (f : MergedKind.Facts) (op : Operation) (k : Nat)
    (b : Provider) (hs : List Header) :
    (pipeline f op).check (.arena k b) = .ok hs ↔
      ∃ m, Needs f b m ∧ Borrows m op hs := by
  rw [Stage.accepts]
  change (∃ m, Needs f (.arena k b) m ∧ Borrows m op hs) ↔ _
  constructor
  · rintro ⟨m,ok,h⟩; cases ok; exact ⟨_,by assumption,h⟩
  · rintro ⟨m,ok,h⟩; exact ⟨_,.arena ok,h⟩

-- spec: mem.alloc.needs
def client (a : Ty) (m : Pair) : List Header := (.exclusive,a) :: headers m

-- spec: mem.alloc.needs
theorem three (h : Needs f a m) (t : Ty) :
    (client t m).length = 3 ∧ (client t m).tail = borrow m .free ∧ PermittedPair f m :=
  ⟨rfl,rfl,permitted h⟩

-- spec: mem.alloc.needs
theorem no_parts (a : Ty) (r : PermissionParts.Empty m.read) (w : PermissionParts.Empty m.write)
    (c : MergedSide.Frame) :
    call c (client a m) = call c [(.exclusive,a)] := by
  have none (i : Nat) (k : UnitOperand.Borrow) (t : Ty) (e : PermissionParts.Empty t) :
      BorrowParts.requests i k t = [] :=
    List.map_eq_nil_iff.mp ((BorrowParts.one_entry i k t).1.trans ((PermissionParts.empty t).mpr e))
  simp only [call,client,headers,block,none _ _ _ r,none _ _ _ w,List.nil_append]

-- spec: mem.alloc.needs
theorem malloc (t : Ty) (c : MergedSide.Frame) (keys : List Nat) (f : MergedKind.Facts) :
    project f (keys.foldr Provider.arena .malloc) = .ok empty ∧
    call c (client t empty) = call c [(.exclusive,t)] :=
  ⟨owned ..,no_parts t ((PermissionParts.empty _).mp (by rw [empty,unit,PermissionParts.parts]; rfl))
    ((PermissionParts.empty _).mp (by rw [empty,unit,PermissionParts.parts]; rfl)) c⟩

end Reference.Validity.AllocatorNeeds
