import Reference.Validity.AliasFocus
import Reference.Validity.BundleNamed

/-! The place judgment supplies the backing path, ordinary type, accessible mode and content at the binding. An accessor result uses its projected name. A covering array view has already selected the array as backing. Index identities here denote evaluated operands. -/
namespace Reference.Validity.AliasBind
open YieldBase SepPair AliasType BundleIndex

-- spec: values.alias values.alias.meaning core.check.hold
structure Arg (V : Type) where
  actual : SepPath.Place
  type : Ty
  authority : Loan
  current : Option V

-- spec: values.alias values.alias.meaning core.check.hold
structure Binding where
  key : Nat
  block : Nat
  mode : Loan
  actual : SepPath.Place
  saved : List Fixed
  type : Ty

-- spec: values.alias values.alias.meaning core.check.hold
def reservation (b : Binding) : Use := ⟨b.actual,mode b.mode⟩

-- spec: values.alias values.alias.meaning core.check.hold
def active (b : Binding) (prior : List Use) := reservation b :: prior

-- spec: values.alias values.alias.meaning core.check.hold
structure Start (V : Type) where
  name : Binding
  initial : V

variable {V : Type} (proofs : SepHoles.Solver) (prior : List Use)
    (env : Env) (key block : Nat) (m : Loan)

-- spec: values.alias values.alias.meaning core.check.hold
def bind (p : SepPath.Place) (t : Ty) : Binding :=
  ⟨key,block,m,p,freeze env p.path,t⟩

-- spec: values.alias values.alias.meaning core.check.hold
def Fresh (p : SepPath.Place) := key ≠ p.root ∧ ∀ u ∈ prior, key ≠ u.place.root

-- spec: values.alias values.alias.meaning core.check.hold
def fresh (p : SepPath.Place) :=
  decide (key ≠ p.root) && prior.all (fun u => decide (key ≠ u.place.root))

-- spec: values.alias values.alias.meaning core.check.hold
theorem unused (p : SepPath.Place) : fresh prior key p = true ↔ Fresh prior key p := by
  simp [fresh,Fresh]

-- spec: values.alias values.alias.meaning core.check.hold
def Opens (arg : Arg V) (o : Start V) :=
  Ordinary arg.type ∧ Provides arg.authority m ∧ Fresh prior key arg.actual ∧
  AliasGuard.Clear proofs prior ⟨arg.actual,mode m⟩ ∧ arg.current = some o.initial ∧
  o.name = bind env key block m arg.actual arg.type

-- spec: values.alias values.alias.meaning core.check.hold
def enter (arg : Arg V) : Except Unit (Start V) :=
  if proper arg.type && can arg.authority m && fresh prior key arg.actual then do
    let _ ← AliasGuard.test proofs prior ⟨arg.actual,mode m⟩
    match arg.current with
    | none => .error ()
    | some v => .ok ⟨bind env key block m arg.actual arg.type,v⟩
  else .error ()

-- spec: values.alias values.alias.meaning core.check.hold
theorem entered (arg : Arg V) (o : Start V) :
    enter proofs prior env key block m arg = .ok o ↔ Opens proofs prior env key block m arg o := by
  rcases arg with ⟨p,t,r,_|v⟩ <;> cases o <;>
    simp [enter,guard_success,bind_ok,clean,permission,unused,Opens,
      and_assoc] <;> simp [eq_comm,and_comm,and_assoc]
  intros
  exact ⟨fun ⟨u,h⟩ => (AliasGuard.tested ..).mp (by cases u; exact h.symm),
    fun h => ⟨(),((AliasGuard.tested ..).mpr h).symm⟩⟩

-- spec: values.alias values.alias.meaning core.check.hold
def stage (V : Type) := Stage.ofDecision (enter (V := V) proofs prior env key block m)
  (Opens proofs prior env key block m) (entered proofs prior env key block m)

variable {proofs prior env key block m} {arg : Arg V} {o : Start V}

-- spec: values.alias values.alias.not-value values.alias.fixed core.check.hold
theorem identity (h : Opens proofs prior env key block m arg o) :
    o.name.actual = arg.actual ∧ o.name.mode = m ∧ o.name.type = arg.type ∧
    arg.current = some o.initial ∧ o.name.saved = freeze env arg.actual.path := by
  rw [h.2.2.2.2.2]; exact ⟨rfl,rfl,rfl,h.2.2.2.2.1,rfl⟩

-- spec: values.alias values.alias.fixed core.check.hold
theorem fixed (h : Opens proofs prior env key block m arg o) :
    o.name.saved.flatMap temps = (arg.actual.path.flatMap operands).map (save env) := by
  rw [(identity h).2.2.2.2,once]

-- spec: values.alias core.check.hold values.alias.exclusive
theorem records (h : Opens proofs prior env key block m arg o) :
    active o.name prior = ⟨arg.actual,mode m⟩ :: prior ∧
    (∀ u ∈ active o.name prior, o.name.key ≠ u.place.root) := by
  rw [h.2.2.2.2.2]
  exact ⟨rfl,List.forall_mem_cons.mpr h.2.2.1⟩

-- spec: core.check.hold values.alias.exclusive
theorem compatible (k : SepProof.Kernel) (recheck : SepHoles.Rechecks proofs k)
    (sound : SepProof.Correct k v) (old : prior.Pairwise (SepSafety.Compatible v))
    (h : Opens proofs prior env key block m arg o) :
    (active o.name prior).Pairwise (SepSafety.Compatible v) := by
  rw [(records h).1,List.pairwise_cons]
  exact ⟨AliasGuard.permits _ _ k recheck sound h.2.2.2.1,old⟩

end Reference.Validity.AliasBind
