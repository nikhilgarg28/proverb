import Reference.Validity.AliasNormal

/-! On a single typed slot the store is an optional value. The outer option on the operand records a failed lookup. Even a present slot can be empty, so the input and exit judgments must both check initialization. -/
namespace Reference.Validity.AliasCases
open AliasBind AliasExecute AliasProgram AliasNormal AliasCell AliasCall YieldBase
open SepCases (solve root)
variable {V : Type}

-- spec: values.alias values.alias.meaning
def tree : Option V → ScopeEnd.Tree V
  | none => .moved
  | some x => .whole .plain x

-- spec: values.alias values.alias.meaning
def scalar (V : Type) (m : Loan) : Context (Option V) V :=
  ⟨solve,[],fun _ => .literal 0,1,2,m,fun _ => AliasFocus.whole _,tree⟩

-- spec: values.alias values.alias.meaning
def arg (p : SepPath.Place) (x : V) : Arg (Option V) := ⟨p,.atom 1,.exclusive,some (some x)⟩

-- spec: values.alias values.alias.meaning
def use (a : Act V) : Item V := .instruction ⟨[],.through [] a⟩

-- spec: values.alias values.alias.meaning
def outside (q : AliasGuard.Query) : Item V := .instruction ⟨[],.outside q⟩

-- spec: values.alias values.alias.meaning
def sample (x : V) (pre : List (Item V)) : Input (Option V) V :=
  ⟨arg root x,block (scalar V .exclusive) pre []⟩

-- spec: values.alias values.alias.meaning values.modes.bare values.alias.not-value
theorem move_out (x : V) :
    (stage (scalar V .shared)).check (sample x [use (.value false)]) = .error () := rfl

-- spec: values.alias values.alias.meaning values.modes.bare values.alias.not-value
theorem copy (x : V) :
    let c := scalar V .shared
    let pre := [use (.value true)]
    (stage c).check (sample x pre) =
      .ok (output c (arg root x) pre [] ⟨some x,[some x]⟩ x) := by
  dsimp only
  rw [success]
  exact done _ _ [use (.value true)] [] (some x) _ ((entered ..).mp rfl)
    ⟨_,_,rfl⟩ (by simp [BundleExtent.Stays,use,stamp,BundleExtent.Crosses]) ((AliasBody.computed ..).mp rfl) rfl

-- spec: values.alias values.alias.meaning values.alias.fixed values.modes.bare
theorem swap (x y : V) :
    let c := scalar V .exclusive
    let pre := [use (.value false),use (.assign y)]
    (stage c).check (sample x pre) =
      .ok (output c (arg root x) pre [] ⟨some y,[some x,none]⟩ y) := by
  dsimp only
  rw [success]
  exact done _ _ [use (.value false),use (.assign y)] [] (some x) _ ((entered ..).mp rfl)
    ⟨_,_,rfl⟩ (by simp [BundleExtent.Stays,use,stamp,BundleExtent.Crosses]) ((AliasBody.computed ..).mp rfl) rfl

-- spec: values.alias values.alias.meaning values.alias.fixed core.check.hold
theorem empty (v : Nat) :
    let c := scalar Nat .exclusive
    (stage c).check ⟨⟨root,.atom 1,.exclusive,some none⟩,[use (.assign v)]⟩ = .error () := rfl

-- spec: values.alias values.alias.fixed
theorem slice (sort reverse : V → V) (x : V) :
    let c := scalar V .exclusive
    let p : SepPath.Place := ⟨0,[.range 1 2]⟩
    let pre := [use (.mutate .methodCall sort),use (.mutate .methodCall reverse)]
    let post := [outside (.current .runtime ⟨root,.write⟩)]
    (stage c).check ⟨arg p x,block c pre post⟩ =
      .ok (output c (arg p x) pre post
        ⟨some (reverse (sort x)),[some x,some (sort x)]⟩ (reverse (sort x))) := by
  dsimp only
  rw [success]
  apply done _ _ _ _ (some x)
  · exact (entered ..).mp rfl
  · exact ⟨_,_,rfl⟩
  · simp [BundleExtent.Stays,use,stamp,BundleExtent.Crosses]
  · exact (AliasBody.computed ..).mp rfl
  · rfl

-- spec: values.alias values.alias.fixed values.second-class
theorem redirect (p : SepPath.Place) :
    (stage (scalar Nat .exclusive)).check (sample 3 [use (.redirect p)]) = .error () := rfl

-- spec: values.alias values.alias.meaning
theorem lost (v : Nat) :
    (stage (scalar Nat .exclusive)).check (sample v [use (.value false)]) = .error () := by
  rw [failure]
  rintro ⟨out,h⟩
  obtain ⟨_,_,_,_,⟨s,hx,_,r⟩,e,_⟩ := h
  change some (some v) = some s at hx
  cases hx
  have run : AliasBody.Runs SepCases.solve [⟨root,.write⟩] 1 .exclusive
      (scalar Nat .exclusive).layout (some v) [⟨[],.through [] (.value false)⟩] ⟨none,[some v]⟩ :=
    (AliasBody.computed ..).mp rfl
  have eq := (AliasBody.stage ..).unique r run
  have t := e.2
  rw [eq,← (BundleExit.planned ..).mpr e.1] at t
  exact (ImplicitPack.initialized (ScopeEnd.Tree.moved (V := Nat))).mp
    (by obtain ⟨w,u,_⟩ := t; exact ⟨w,u⟩) .here

end Reference.Validity.AliasCases
