import Reference.Validity.BundleEnd
import Reference.Validity.RestCases

/-! The identities 0 and 1 name two already typed places. Symbolic snapshots let the examples check exactly where the final observations go. Their values and the generic step functions need no copying assumption. -/
namespace Reference.Validity.BundleCases
open LoanShape LoanFacts LoanCases BundleBorrow RestFrame RestRelease TupleValues

-- spec: values.place.tuple
def home (i : Nat) : Address := ⟨i,[],0,1⟩

-- spec: values.place.tuple
def localPlace (i : Nat) : Binding := ⟨⟨i,[]⟩,home i,some .exclusive,true⟩

-- spec: values.place.tuple
def env (b : Nat → Binding) (x y : Nat) : Env :=
  ⟨context (known 0 1 7) 3 (fun i => datum (if i = 0 then x else y)),b,[],SepCases.solve⟩

-- spec: values.place.tuple
def pair := part (part .nil)

-- spec: values.place.tuple
def input (a b : PermissionPlan.Mode) (j : Nat) : Source :=
  .place a 0 (.place b j .nil)

-- spec: values.place.tuple
def plain := env localPlace 1 2

-- spec: values.place.tuple
def swapAt (a b : Address) (x y : Nat) : Request Value :=
  ⟨.parent,[],[(a,some (datum y)),(b,some (datum x))]⟩

-- spec: values.place.tuple
def swap (b : Nat → Binding) (x y : Nat) :=
  BundleEnd.lend (env b x y) .exclusive (RestTypes.any Value) pair (input .write .write 1)

-- spec: values.place.tuple
theorem swapped (x y : Nat) :
    (swap localPlace x y).check (swapAt (home 0) (home 1) x y) =
      .ok [(home 0,datum y),(home 1,datum x)] := rfl

-- spec: values.place.tuple
def mixed (i : Nat) : Binding :=
  if i = 0 then ⟨⟨0,[.field 0]⟩,⟨0,[0],0,1⟩,some .exclusive,true⟩
  else ⟨⟨1,[.elem 1]⟩,⟨1,[],1,1⟩,some .exclusive,true⟩

-- spec: values.place.tuple
theorem field_element :
    let a : Address := ⟨0,[0],0,1⟩
    let b : Address := ⟨1,[],1,1⟩
    (swap mixed 1 4).check (swapAt a b 1 4) = .ok [(a,datum 4),(b,datum 1)] := rfl

-- spec: values.place.tuple
theorem shared :
    (BundleEnd.lend (env localPlace 5 1) .shared (RestTypes.any Value) pair
      (input .read .read 1)).check ⟨.parent,[],[]⟩ =
      .ok [(home 0,datum 5),(home 1,datum 1)] ∧
    (BundleBorrow.stage plain .shared pair).check (input .read .read 0) =
      .ok (.one 0 (.one 0 .nil)) := ⟨rfl,rfl⟩

-- spec: values.place.tuple
theorem generic (f g : Nat → Nat → Nat) (x y : Nat) :
    let l := f (f x 1) 2
    let r := g (g y 1) 2
    (BundleEnd.lend (env localPlace x y) .exclusive (RestTypes.any Value) pair
      (input .write .write 1)).check
        ⟨.parent,[],[(home 0,some (datum l)),(home 1,some (datum r))]⟩ =
          .ok [(home 0,datum l),(home 1,datum r)] := rfl

-- spec: values.place.tuple
theorem wrong_mode :
    (BundleBorrow.stage plain .exclusive pair).check (input .write .read 1) =
      .error (.inl (.inl (.inl (.inl ())))) ∧
    (BundleBorrow.stage plain .exclusive pair).check (input .write .take 1) =
      .error (.inl (.inl (.inl (.inl ())))) := ⟨rfl,rfl⟩

-- spec: values.place.tuple
def restrict (a : Option YieldBase.Loan) (full : Bool) :=
  env (fun i => if i = 0 then localPlace 0 else
    {localPlace i with authority := a,whole := full}) 0 2

-- spec: values.place.tuple
theorem nonplace :
    (BundleBorrow.stage (restrict none true) .exclusive pair).check (input .write .write 1) =
      .error (.inl (.inr ())) ∧
    (BundleBorrow.stage (restrict (some .shared) true) .exclusive pair).check (input .write .write 1) =
      .error (.inl (.inr ())) ∧
    (BundleBorrow.stage (restrict (some .exclusive) false) .exclusive pair).check (input .write .write 1) =
      .error (.inl (.inr ())) := ⟨rfl,rfl,rfl⟩

-- spec: values.place.tuple
theorem twice :
    (BundleBorrow.stage plain .exclusive pair).check (input .write .write 0) =
      .error (.inr ()) := rfl

-- spec: values.place.tuple
theorem owned :
    (BundleShape.typing plain.reads .take pair).check (input .read .read 1) =
      .error (.inl ()) := rfl

-- spec: values.place.tuple
theorem nested :
    (BundleBorrow.stage plain .exclusive (.nested (.rigid 0) pair (part .nil))).check
      (.nested (input .write .write 1) (.place .write 1 .nil)) = .error (.inr ()) ∧
    (BundleBorrow.stage (env localPlace 0 1) .shared (triple 0 1)).check (argument none) =
      .ok (.one 0 (.one 1 .nil)) := ⟨rfl,rfl⟩

end Reference.Validity.BundleCases
