import Reference.Validity.SignatureFields

/-! A client consumes the expanded values in binding order. The
resolver aligns binder identities and specializes the trait applications
chosen for restatement at the implementation. The comparison consumes
the checked expansions of those applications, never their names alone. -/
namespace Reference.Validity.SignatureView
open SignatureCall SignatureEntry SignatureFields OpeningAudience

-- spec: logic.unfold.signature logic.unfold.open gen.trait.contract.restate
def view (ys : List Entry) := ys.map Entry.binding

-- spec: logic.unfold.signature logic.unfold.open
def imported (bs : List Binding) : List Field := bs.map fun b => ⟨b.position,.plain b.type⟩

-- spec: logic.unfold.signature logic.unfold.open
theorem no_openings (bs : List Binding) :
    (imported bs).flatMap (fun x => SignatureTree.sites x.term) = [] := by
  induction bs with
  | nil => rfl
  | cons => simp [imported,SignatureTree.sites]

-- spec: logic.unfold.signature logic.unfold.open logic.unfold.privacy
theorem reuse (a : Audience) (f : Frame) (xs : List Field) (ys : List Entry)
    (ok : Scoped a f xs ys) (client : Frame) :
    scan a {client with policy := f.policy} (imported (view ys)) =
      .ok ((view ys).map (fun b => ⟨b,[]⟩)) := by
  apply (SignatureFields.accepted ..).mpr
  induction ok generalizing client with
  | nil => exact .nil
  | @cons f x y xs ys head _ ih =>
    apply Scoped.cons _ (ih (next client y.binding))
    exact ⟨.plain y.binding.type,.plain,rfl,.plain,(SignatureEntry.imported _ _ _ _ head client).2.2⟩

-- spec: logic.unfold.signature gen.trait.contract.restate
inductive Selection where
  | concrete
  | throughBound

-- spec: logic.unfold.signature gen.trait.contract.restate
def select (original impl : List Entry) : Selection → List Binding
  | .concrete => view impl
  | .throughBound => view original

-- spec: logic.unfold.signature gen.trait.contract.restate
def restate (expected impl : List Entry) : Except Unit (List Binding) :=
  if view expected = view impl then .ok (view impl) else .error ()

-- spec: logic.unfold.signature gen.trait.contract.restate
theorem accepted (expected impl : List Entry) (out : List Binding) :
    restate expected impl = .ok out ↔ view expected = out ∧ view impl = out := by
  unfold restate
  split
  · next eq => simp [eq]
  · next ne => simp; exact fun h => fun eq => ne (h.trans eq.symm)

-- spec: logic.unfold.signature gen.trait.contract.restate
theorem rejected (expected impl : List Entry) (e : Unit) :
    restate expected impl = .error e ↔ view expected ≠ view impl := by
  cases e
  simp [restate]

-- spec: logic.unfold.signature gen.trait.contract.restate
def stage (expected : List Entry) : Stage (List Entry) (List Binding) Unit :=
  ⟨fun impl out => view expected = out ∧ view impl = out,
    fun impl _ => view expected ≠ view impl,restate expected,accepted expected,rejected expected⟩

-- spec: logic.unfold.signature gen.trait.contract.restate
theorem clients (original expected impl : List Entry) (bs : List Binding)
    (ok : restate expected impl = .ok bs) :
    select original impl .concrete = bs ∧ select original impl .throughBound = view original ∧
    select original impl .concrete = view expected := by
  obtain ⟨first,second⟩ := (accepted ..).mp ok
  exact ⟨second,rfl,second.trans first.symm⟩

end Reference.Validity.SignatureView
