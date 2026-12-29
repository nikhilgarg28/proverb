import Reference.Validity.ModeMethod

/-! Borrowed portions of the library interfaces. Member identity and
non-permission fields are supplied by ordinary trait checking. The
Allocator method order here is alloc, free. Its logical id has no
permission arguments. -/
namespace Reference.Validity.ModeLibrary
open ModePair ModeMethod BorrowPaths
open PermissionType (Ty)

-- spec: gen.trait.perm.modes gen.std.iter mem.alloc.needs
inductive Family where
  | iterator | drop | allocator (heap : Ty) | mapper | predicate | callback (name : Nat)

-- spec: gen.trait.perm.modes mem.alloc.needs
structure Bounds where
  relaxedDiscard : Bool
  fungible : Bool
  deriving DecidableEq

-- spec: gen.trait.perm.modes
def bounds : Bounds := ⟨true,true⟩

-- spec: gen.trait.perm.modes gen.trait.perm gen.std.iter
def entries : List Entry := [(.shared,.needs),(.exclusive,.needsMut)]

-- spec: gen.trait.perm.modes mem.alloc.needs
def declarations : Family → List (List Entry)
  | .allocator heap => [(.shared,.literal heap) :: entries,entries]
  | _ => [entries]

-- spec: gen.trait.perm.modes mem.alloc.needs
def expected (m : Pair) : Family → List (List Header)
  | .allocator heap => [(.shared,heap) :: headers m,headers m]
  | _ => [headers m]

-- spec: gen.trait.perm.modes mem.alloc.needs
structure Input where
  needs : Option Bounds
  needsMut : Option Bounds
  methods : List (List Entry)

-- spec: gen.trait.perm.modes mem.alloc.needs
def Valid (m : Pair) (fam : Family) (x : Input) (out : List (List Header)) :=
  x.needs = some bounds ∧ x.needsMut = some bounds ∧
    BorrowSource.Align (fun req actual =>
      ∃ hs, ModeMethod.Valid m ⟨req,actual⟩ hs) (declarations fam) x.methods ∧
    out = expected m fam

-- spec: gen.trait.perm.modes mem.alloc.needs
def compare (m : Pair) : List (List Entry) → List (List Entry) → Except Unit (List (List Header))
  | [],[] => .ok []
  | d :: ds,w :: ws =>
    match ModeMethod.check m ⟨d,w⟩,compare m ds ws with
    | .ok hs,.ok tail => .ok (hs :: tail)
    | _,_ => .error ()
  | _,_ => .error ()

-- spec: gen.trait.perm.modes mem.alloc.needs
theorem compared (m : Pair) (ds ws : List (List Entry)) (out : List (List Header)) :
    compare m ds ws = .ok out ↔
      BorrowSource.Align (fun d w => ∃ hs, ModeMethod.Valid m ⟨d,w⟩ hs) ds ws ∧
        out = ds.map (List.map (resolve m)) := by
  constructor
  · induction ds generalizing ws out with
    | nil => cases ws <;> intro a <;> cases a; exact ⟨.nil,rfl⟩
    | cons d ds ih =>
      cases ws with
      | nil => intro a; cases a
      | cons w ws =>
        rw [compare]
        cases h : ModeMethod.check m ⟨d,w⟩ <;> cases t : compare m ds ws <;>
          intro a <;> cases a
        obtain ⟨tail,rfl⟩ := ih _ _ t
        have ok := (ModeMethod.checked ..).mp h
        exact ⟨.cons ⟨_,ok⟩ tail,congrArg (· :: _) ((resolved ..).mpr ok.2.1).symm⟩
  · rintro ⟨matchAll,rfl⟩
    induction matchAll with
    | nil => rfl
    | cons a _ ih =>
      obtain ⟨hs,ok⟩ := a
      rw [compare,(ModeMethod.checked ..).mpr ok,ih,List.map_cons,(resolved ..).mpr ok.2.1]

-- spec: gen.trait.perm.modes mem.alloc.needs
def check (m : Pair) (fam : Family) (x : Input) : Except Unit (List (List Header)) :=
  if x.needs = some bounds ∧ x.needsMut = some bounds then
    compare m (declarations fam) x.methods
  else .error ()

-- spec: gen.trait.perm.modes gen.std.iter mem.alloc.needs
theorem checked (m : Pair) (fam : Family) (x : Input) (out : List (List Header)) :
    check m fam x = .ok out ↔ Valid m fam x out := by
  have eq : (declarations fam).map (List.map (resolve m)) = expected m fam := by
    cases fam <;> rfl
  rw [check]; split
  · rename_i h
    rw [compared,eq]
    exact ⟨fun u => ⟨h.1,h.2,u⟩,fun u => u.2.2⟩
  · rename_i no
    exact iff_of_false (by intro a; cases a) (fun h => no ⟨h.1,h.2.1⟩)

-- spec: gen.trait.perm.modes
def stage (m : Pair) (fam : Family) :=
  Stage.ofDecision (check m fam) (Valid m fam) (checked m fam)

-- spec: gen.trait.perm.modes gen.trait.perm gen.std.iter
theorem iterator (m : Pair) :
    check m .iterator ⟨some bounds,some bounds,[entries]⟩ = .ok [headers m] := by
  simp [check,compare,declarations,ModeMethod.check,entries,roles,both,resolve,headers]

-- spec: gen.trait.perm.modes mem.alloc.needs
theorem allocator (m : Pair) (heap : Ty) :
    check m (.allocator heap) ⟨some bounds,some bounds,[((.shared,.literal heap) :: entries),entries]⟩ =
      .ok [(.shared,heap) :: headers m,headers m] := by
  simp [check,compare,declarations,ModeMethod.check,entries,roles,both,resolve,headers] <;> rfl

-- spec: gen.trait.perm.modes
theorem names_or_types (m : Pair) (fam : Family) :
    check m fam ⟨some bounds,some bounds,
      (expected m fam).map (List.map (fun h => (h.1,.literal h.2)))⟩ = .ok (expected m fam) := by
  cases fam <;> simp [check,compare,declarations,expected,ModeMethod.check,entries,roles,
    both,resolve,headers] <;> rfl

end Reference.Validity.ModeLibrary
