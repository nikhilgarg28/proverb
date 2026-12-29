import Reference.Validity.ModePair

/-! At a method using the pair, the two selected entries occur in
declaration order among any number of common requirements. Ordinary
signature agreement checks the other fields and their positions.
A spelling may refer to either associated name or a normalized type. -/
namespace Reference.Validity.ModeMethod
open PermissionType ModePair BorrowPaths
open UnitOperand (Borrow)

-- spec: gen.trait.perm.modes gen.trait.perm
inductive Ref where
  | needs | needsMut | literal (t : Ty)

-- spec: gen.trait.perm.modes
abbrev Entry := Borrow × Ref

-- spec: gen.trait.perm.modes
def roles : Entry → Option (Borrow × Borrow)
  | (k,.needs) => some (k,.shared)
  | (k,.needsMut) => some (k,.exclusive)
  | (_,.literal _) => none

-- spec: gen.trait.perm.modes
def both : List (Borrow × Borrow) := [(.shared,.shared),(.exclusive,.exclusive)]

-- spec: gen.trait.perm.modes
def resolve (m : Pair) : Entry → Header
  | (k,.needs) => (k,m.read)
  | (k,.needsMut) => (k,m.write)
  | (k,.literal t) => (k,t)

-- spec: gen.trait.perm.modes gen.trait.contract
inductive Instantiates (m : Pair) : Entry → Header → Prop where
  | needs : Instantiates m (k,.needs) (k,m.read)
  | needsMut : Instantiates m (k,.needsMut) (k,m.write)
  | literal : Instantiates m (k,.literal t) (k,t)

-- spec: gen.trait.perm.modes gen.trait.contract
theorem resolved (m : Pair) (xs : List Entry) (hs : List Header) :
    xs.map (resolve m) = hs ↔ BorrowSource.Align (Instantiates m) xs hs := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      refine .cons ?_ ih
      rcases x with ⟨k,_|_|_⟩ <;> constructor
  · intro h; induction h with
    | nil => rfl
    | cons one _ ih => cases one <;> rw [List.map_cons,ih] <;> rfl

-- spec: gen.trait.perm.modes
structure Method where
  declared : List Entry
  actual : List Entry

-- spec: gen.trait.perm.modes gen.trait.contract
def Valid (m : Pair) (x : Method) (hs : List Header) :=
  x.declared.filterMap roles = both ∧
    BorrowSource.Align (Instantiates m) x.declared hs ∧
    BorrowSource.Align (Instantiates m) x.actual hs

-- spec: gen.trait.perm.modes gen.trait.contract
def check (m : Pair) (x : Method) : Except Unit (List Header) :=
  let expected := x.declared.map (resolve m)
  let supplied := x.actual.map (resolve m)
  if x.declared.filterMap roles = both ∧
    expected.map BorrowWritten.signature = supplied.map BorrowWritten.signature
  then .ok expected else .error ()

-- spec: gen.trait.perm.modes gen.trait.contract
theorem checked (m : Pair) (x : Method) (hs : List Header) :
    check m x = .ok hs ↔ Valid m x hs := by
  simp only [check,Valid,← resolved]
  split
  · rename_i h
    rw [BorrowWritten.exact_list] at h
    exact ⟨fun eq => ⟨h.1,Except.ok.inj eq,h.2.symm.trans (Except.ok.inj eq)⟩,
      fun ok => congrArg Except.ok ok.2.1⟩
  · rename_i h
    rw [BorrowWritten.exact_list] at h
    exact iff_of_false (by intro e; cases e)
      (fun ok => h ⟨ok.1,ok.2.1.trans ok.2.2.symm⟩)

-- spec: gen.trait.perm.modes
def stage (m : Pair) := Stage.ofDecision (check m) (Valid m) (checked m)

-- spec: gen.trait.perm.modes gen.trait.contract
theorem no_omission (h : check m x = .ok hs) :
    x.declared.length = hs.length ∧ x.actual.length = hs.length := by
  obtain ⟨_,d,w⟩ := (checked ..).mp h
  rw [← resolved] at d w
  exact ⟨by rw [← d,List.length_map],by rw [← w,List.length_map]⟩

-- spec: gen.trait.perm.modes gen.trait.contract
theorem surrounding (m : Pair) (x : Method) (hs : List Header)
    (d w : OverrideContract.Contract) (bs : List SignatureCall.Binding) :
    (check m x = .ok hs ∧ OverrideContract.agree d w = .ok bs) ↔
    Valid m x hs ∧ d.header = w.header ∧ SignatureView.view d.fields = bs ∧
      SignatureView.view w.fields = bs := by rw [checked,OverrideContract.matched]

-- spec: gen.trait.perm.modes
def methods (f : MergedKind.Facts) (xs : List Method) (defs : Slots) :
    Except Unit (Pair × List (List Header)) :=
  match ModePair.check f defs with
  | .error _ => .error ()
  | .ok m => (xs.mapM (check m)).map (Prod.mk m)

-- spec: gen.trait.perm.modes
def All (f : MergedKind.Facts) (xs : List Method) (defs : Slots)
    (out : Pair × List (List Header)) :=
  ModePair.Valid f defs out.1 ∧ BorrowSource.Align (Valid out.1) xs out.2

-- spec: gen.trait.perm.modes
theorem all_methods (f : MergedKind.Facts) (xs : List Method) (defs : Slots)
    (out : Pair × List (List Header)) :
    methods f xs defs = .ok out ↔ All f xs defs out := by
  rcases out with ⟨m,hs⟩
  simp only [All,← ModePair.checked,← BorrowSource.aligned (checked m)]
  constructor
  · rw [methods]
    cases h : ModePair.check f defs with
    | error => intro e; cases e
    | ok p =>
      simp only
      cases k : xs.mapM (check p) <;> intro e <;> cases e
      exact ⟨rfl,k⟩
  · rintro ⟨eq,h⟩
    rw [methods,eq]; simp [h,Except.map]

-- spec: gen.trait.perm.modes
def interface (f : MergedKind.Facts) (xs : List Method) :=
  Stage.ofDecision (methods f xs) (All f xs) (all_methods f xs)

-- spec: gen.trait.perm.modes
theorem at_method {i : Nat} (h : methods f xs defs = .ok out) (a : xs[i]? = some x) :
    ∃ hs, out.2[i]? = some hs ∧ Valid out.1 x hs := by
  have ok := ((all_methods ..).mp h).2
  clear h
  generalize out.2 = ys at *
  induction ok generalizing i with
  | nil => simp at a
  | cons one _ ih =>
    cases i with
    | zero => simp at a; subst x; exact ⟨_,rfl,one⟩
    | succ => exact ih a

-- spec: gen.trait.perm.modes
theorem body (ok : check m x = .ok hs) (e : MergedScope.Env) (h : Header)
    (mem : h ∈ hs) (p : MergedPlace.Path) :
    (∃ d ∈ x.declared, Instantiates m d h) ∧
    (∃ a ∈ x.actual, Instantiates m a h) ∧
    MergedOrigin.ReadyPiece e (MergedScope.project e h.1 h.2 p) ∧
    (BorrowFields.components h.2).flatMap PermissionParts.parts =
      (BorrowParts.requests 0 h.1 h.2).map BorrowParts.Need.key := by
  obtain ⟨_,d,a⟩ := (checked ..).mp ok
  exact ⟨BorrowSafety.prior d mem,BorrowSafety.prior a mem,
    MergedOrigin.formed (MergedShape.opened e h.1 h.2) p,BorrowFields.lookup_order ..⟩

end Reference.Validity.ModeMethod
