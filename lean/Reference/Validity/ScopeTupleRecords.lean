import Reference.Validity.ScopeTupleEntries
import Reference.Validity.ScopeTupleExclusive
import Reference.Validity.PermissionInput

/-! Resolved projections of the record examples. Keys identify instantiated
Self types. A bound is tested at the generic declaration. Merely seeing a
concrete instance later supplies no evidence for that declaration. -/
namespace Reference.Validity.ScopeTupleRecords
open ScopeTupleLaw (Ty Env Has)
open ScopeTupleCoexists ScopeTupleSame

-- spec: perm.fungible
structure Captured (R : Type) [Proverb.Charter R] where
  count : Nat
  stake : R
  countFixed : count = 42
  empty : stake = Proverb.Charter.empty

-- spec: perm.fungible
theorem fixed {R : Type} [Proverb.Charter R] (x y : Captured R) : x = y := by
  have a := x.countFixed.trans y.countFixed.symm
  have b := x.empty.trans y.empty.symm
  cases x; cases y; cases a; cases b; rfl

-- spec: perm.fungible
theorem captured {R : Type} [Proverb.Charter R] (w : World (Captured R)) (env : Env)
    (ok : env.declared (.structureType key) = true) (x y : Nat) :
    Agrees w ∧
    (stage env (.atom (.structureType key))).check ⟨.ordinary,[.shared x,.shared y]⟩ =
      .ok (.same x y) ∧
    (stage env (.atom (.structureType key))).check ⟨.ordinary,[.shared x,.shared x]⟩ =
      .ok (.same x x) :=
  ⟨fun _ _ _ _ => fixed ..,(Stage.accepts ..).mpr (.apply (.struct ok)),same_place _ _ _ (.struct ok)⟩

-- spec: perm.fungible
theorem independent :
    letI := ScopeTupleExclusive.quota 1
    let l : Proverb.Charter.Ledger Nat := fun _ => [0,1]
    let w : World Nat := ⟨fun n => n ∈ l 0,id⟩
    Proverb.Charter.Inv l ∧ ¬ Agrees w :=
  ⟨ScopeTupleExclusive.necessary_join.1,
    fun h => Nat.zero_ne_one (h 0 1 (.head _) (.tail _ (.head _)))⟩

-- spec: perm.fungible
theorem wrong_result :
    declaration.check [⟨true,.ordinary,[.sharedSelf,.sharedSelf],false⟩] = .error () := by
  rw [Stage.errors]; rintro ⟨_,h,_⟩; cases h

-- spec: perm.fungible fn.contract.fungible
theorem copy_bound (copy : Bool) (key : Nat) :
    let env : Env := ⟨fun _ => copy,fun _ => false⟩
    let s : ScopeTupleEntries.Slot := ⟨.needs,.atom (.structureType key)⟩
    (ScopeTupleEntries.stage env).check [s] = .ok [s] ↔ copy = true := by
  dsimp only
  rw [ScopeTupleEntries.lone,← ScopeTupleEntries.admitted,ScopeTupleEntries.passes,
    ScopeTupleLaw.inferLaw,ScopeTupleLaw.known]

-- spec: perm.fungible fn.contract.fungible
theorem absent (env : Env) (h : env.declared (.structureType key) = false) :
    (ScopeTupleEntries.stage env).check [⟨.needs,.atom (.structureType key)⟩] = .error () :=
  (ScopeTupleEntries.state env h).1

-- spec: perm.fungible
theorem explicit_key (k : Nat) :
    PermissionInput.collect ⟨none,[k],none⟩ = .ok [k] ∧
    PermissionInput.collect ⟨some k,[k],none⟩ = .ok [k,k] :=
  ⟨PermissionInput.single_entry ..,PermissionInput.written_and_passed ..⟩

-- spec: perm.fungible
theorem fresh_key (h : k ≠ j) :
    ¬ ∃ xs, PermissionInput.collect ⟨some (k : Nat),[j],none⟩ = .ok xs ∧
      ∀ n ∈ xs, n = k := by
  rintro ⟨xs,hx,agree⟩
  rw [PermissionInput.written_and_passed,Except.ok.injEq] at hx
  subst xs; exact h (agree j (.tail _ (.head _))).symm

-- spec: perm.fungible
theorem undetermined :
    PermissionInput.collect (A := Nat) ⟨none,[],none⟩ = .error () := rfl

-- spec: perm.fungible
theorem relay (key owner : Nat) :
    let right := EntryValue.Operand.mk (some ⟨key,owner⟩) .move
    EntryValue.take key false right = .ok none ∧
    ∀ old, EntryValue.take key false right = .ok old →
      EntryValue.take key false ⟨old,.move⟩ = .error () ∧
      EntryValue.take key false ⟨right.value,.move⟩ = .ok none := by
  have moved : EntryValue.take key false ⟨some ⟨key,owner⟩,.move⟩ = .ok none :=
    (EntryValue.taken ..).mpr .moved
  refine ⟨moved,?_⟩
  intro old h
  cases Except.ok.inj (moved.symm.trans h)
  exact ⟨rfl,moved⟩

-- spec: perm.fungible perm.fungible.held
theorem marker (x y : Unit) : x = y := by cases x; cases y; rfl

-- spec: perm.fungible perm.fungible.held
theorem two_cases :
    ¬ Agrees (V := Bool) ⟨fun _ => True,fun i => i == 0⟩ := by
  intro h; have bad : true = false := h 0 1 trivial trivial; cases bad

-- spec: perm.fungible perm.fungible.held
theorem count :
    ¬ Guarantees (V := Nat) ⟨fun i => i ≤ 1,id⟩ (fun _ _ => True) :=
  fun h => Nat.zero_ne_one (h 0 1 (Nat.zero_le _) (Nat.le_refl _) trivial)

-- spec: perm.fungible perm.fungible.held
theorem phantom (env : Env) (ok : env.declared (.structureType n) = true) (x y : Nat) :
    (stage env (.atom (.structureType n))).check ⟨.ordinary,[.shared x,.shared y]⟩ =
      .ok (.same x y) ∧ Agrees (V := Unit) ⟨fun _ => True,fun _ => ()⟩ :=
  singleton env _ (.struct ok) () x y

end Reference.Validity.ScopeTupleRecords
