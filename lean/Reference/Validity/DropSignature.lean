import Reference.Validity.PermissionNotation
import Reference.Validity.DropMember

/-! The Drop interface at resolved Self. Member lookup and duplicate
declaration checks precede this stage. The supplied class and size
queries are the type formation context. A borrowed member can be
unsized. A by-value result must be a legal result type. -/
namespace Reference.Validity.DropSignature
open PermissionType PermissionNotation EquationPattern SignatureCall OverrideContract

-- spec: values.drop.contract gen.trait.perm.modes
structure Context where
  fungible : Ty → Bool
  byValue : Ty → Bool

-- spec: values.drop.contract gen.trait.perm.modes
structure Slots where
  needs : Option Ty
  needsMut : Option Ty
  gives : Option Ty

-- spec: values.drop.contract gen.trait.perm.modes
structure Members where
  needs : Ty
  needsMut : Ty
  gives : Ty

-- spec: values.drop.contract gen.assoc.discard
def member : DropMember.Decl := ⟨[],false,⟨true,.unrestricted⟩⟩

-- spec: values.drop.contract gen.assoc.discard
theorem relaxed (m : Option DropStatus.Contract) :
    (DropMember.stage ⟨false,m⟩).check member = .ok ⟨false,m⟩ := by
  rw [DropMember.checked]
  exact ⟨by simp [DropMember.Legal,member],
    ⟨by simp,by simp [member],DropBound.unrestricted _⟩,rfl⟩

-- spec: values.drop.contract gen.trait.perm.modes
def slots (m : Members) : Slots := ⟨some m.needs,some m.needsMut,some m.gives⟩

-- spec: values.drop.contract gen.trait.perm.modes
def Valid (c : Context) (i : Slots) (m : Members) :=
  i = slots m ∧ c.fungible m.needs = true ∧ c.fungible m.needsMut = true ∧
    c.fungible m.gives = true ∧ c.byValue m.gives = true

-- spec: values.drop.contract gen.trait.perm.modes
def check (c : Context) : Slots → Except Unit Members
  | ⟨some a,some b,some g⟩ =>
    if c.fungible a && c.fungible b && c.fungible g && c.byValue g then
      .ok ⟨a,b,g⟩
    else .error ()
  | _ => .error ()

-- spec: values.drop.contract gen.trait.perm.modes
theorem checked (c : Context) (i : Slots) (m : Members) :
    check c i = .ok m ↔ Valid c i m := by
  rcases i with ⟨_|a,_|b,_|g⟩ <;> try solve | simp [check,Valid,slots]
  rw [check]
  split <;> rename_i h <;> simp only [Bool.and_eq_true,and_assoc] at h
  · constructor
    · rintro e; cases e; exact ⟨rfl,h⟩
    · rintro ⟨e,_⟩; cases m; cases e; rfl
  · refine iff_of_false (by intro e; cases e) ?_
    rintro ⟨e,ok⟩; cases m; cases e; exact h ok

-- spec: values.drop.contract gen.trait.perm.modes
def stage (c : Context) : Stage Slots Members Unit :=
  Stage.ofDecision (check c) (Valid c) (checked c)

-- spec: values.drop.contract gen.trait.perm.modes
theorem required (c : Context) (i : Slots)
    (missing : i.needs = none ∨ i.needsMut = none ∨ i.gives = none) :
    check c i = .error () := by
  cases h : check c i with
  | error e => cases e; rfl
  | ok m =>
    obtain ⟨rfl,_⟩ := (checked ..).mp h
    simp [slots] at missing

-- spec: values.drop.contract gen.trait.perm.modes
def types (self : Expr) (m : Members) : List Binding :=
  [⟨.parameter 0,self⟩,⟨.need 0,code m.needs⟩,
    ⟨.need 1,code m.needsMut⟩,⟨.gives,code m.gives⟩]

-- spec: values.drop.contract gen.trait.perm.modes gen.trait.contract
theorem same_types (self : Expr) (p q : Members) :
    types self p = types self q ↔ p = q := by
  constructor
  · intro h
    simp only [types,List.cons.injEq,Binding.mk.injEq,true_and,and_true] at h
    cases p; cases q
    exact Members.mk.injEq .. |>.mpr
      ⟨faithful _ _ h.1,faithful _ _ h.2.1,faithful _ _ h.2.2⟩
  · rintro rfl; rfl

-- spec: values.drop.contract gen.trait.perm.modes
inductive Mode where
  | byValue | shared | mutable

-- spec: values.drop.contract gen.trait.perm.modes
def mode : Mode → Expr
  | .byValue => .leaf (.form 0)
  | .shared => .leaf (.form 1)
  | .mutable => .leaf (.form 2)

-- spec: values.drop.contract gen.trait.perm.modes
def header (receiver : Mode) : Header :=
  ⟨.runtime,[mode receiver,mode .shared,mode .mutable,mode .byValue],[],[]⟩

-- spec: values.drop.contract gen.trait.perm.modes
def signature (receiver : Mode) (self : Expr) (m : Members) : Contract :=
  ⟨header receiver,(types self m).map (fun b => ⟨b,[]⟩)⟩

-- spec: values.drop.contract gen.trait.perm.modes gen.trait.contract
theorem exact_signature (self : Expr) (m : Members) (w : Contract) (bs : List Binding) :
    agree (signature .mutable self m) w = .ok bs ↔
      w.header = header .mutable ∧ SignatureView.view w.fields = types self m ∧
      bs = types self m := by
  rw [OverrideContract.matched]
  simp only [signature,SignatureView.view,List.map_map,Function.comp_def]
  constructor
  · rintro ⟨e,h,k⟩; exact ⟨e.symm,k.trans h.symm,h.symm⟩
  · rintro ⟨e,h,rfl⟩; exact ⟨e.symm,rfl,h⟩

-- spec: values.drop.contract gen.trait.perm.modes
def restate (self : Expr) (w : Contract) (m : Members) : Except Unit Members :=
  (agree (signature .mutable self m) w).map (fun _ => m)

-- spec: values.drop.contract gen.trait.perm.modes gen.trait.contract
theorem restated (self : Expr) (w : Contract) (m out : Members) :
    restate self w m = .ok out ↔
      w.header = header .mutable ∧ SignatureView.view w.fields = types self m ∧ m = out := by
  unfold restate
  cases h : agree (signature .mutable self m) w with
  | ok bs =>
    obtain ⟨head,fields,_⟩ := (exact_signature ..).mp h
    simp [Except.map,head,fields]
  | error e =>
    exact iff_of_false (by intro bad; cases bad) (fun ok => by
      have yes := (exact_signature self m w _).mpr ⟨ok.1,ok.2.1,rfl⟩
      rw [h] at yes; cases yes)

-- spec: values.drop.contract gen.trait.perm.modes
def comparison (self : Expr) (w : Contract) : Stage Members Members Unit :=
  Stage.ofDecision (restate self w)
    (fun m o => w.header = header .mutable ∧ SignatureView.view w.fields = types self m ∧ m = o)
    (restated self w)

-- spec: values.drop.contract gen.trait.perm.modes
def pipeline (c : Context) (self : Expr) (w : Contract) : Stage Slots Members (Sum Unit Unit) :=
  (stage c).thenDo (comparison self w)

-- spec: values.drop.contract gen.trait.perm.modes gen.trait.contract
theorem accepted (c : Context) (self : Expr) (w : Contract) (i : Slots) (m : Members) :
    (pipeline c self w).check i = .ok m ↔
      Valid c i m ∧ w.header = header .mutable ∧ SignatureView.view w.fields = types self m := by
  rw [Stage.accepts]
  change (∃ a, Valid c i a ∧ w.header = header .mutable ∧
    SignatureView.view w.fields = types self a ∧ a = m) ↔ _
  exact ⟨by rintro ⟨_,h,d,f,rfl⟩; exact ⟨h,d,f⟩,fun h => ⟨_,h.1,h.2.1,h.2.2,rfl⟩⟩

end Reference.Validity.DropSignature
