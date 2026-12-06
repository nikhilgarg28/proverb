import Proverb.Check
open Proverb.ProofKernel

private def c (name : String) : Term := .constant name []
private def cu (name : String) (us : List Nat) : Term := .constant name us
private def a (f : Term) (xs : List Term) : Term := xs.foldl Term.app f
private def n (x : Nat) : Term := .nat (toString x)
private def eq (x y : Term) : Term := a (cu "Eq" [1]) [c "Nat",x,y]
private def refl (x : Term) : Term := a (cu "Eq.refl" [1]) [c "Nat",x]

private def propId : Term := .lam (.sort 0) (.lam (.bound 0) (.bound 0))
private def propIdType : Term := .pi (.sort 0) (.pi (.bound 0) (.bound 1))
private def typeId : Term := .lam (.sort 1) (.lam (.bound 0) (.bound 0))
private def typeIdType : Term := .pi (.sort 1) (.pi (.bound 0) (.bound 1))
private def applyType : Term :=
  .pi (.sort 1) (.pi (.sort 1) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.bound 2) (.bound 2))))
private def applyValue : Term :=
  .lam (.sort 1) (.lam (.sort 1) (.lam (.pi (.bound 1) (.bound 1)) (.lam (.bound 2) (.app (.bound 1) (.bound 0)))))

private def le (x y : Term) : Term := a (c "Nat.le") [x,y]
private def succ (x : Term) : Term := .app (c "Nat.succ") x
private def numeralOrder (x y : Nat) : Term :=
  let add := fun k => a (c "Nat.add") [n x, k]
  let motive := .lam (c "Nat") (le (n x) (add (.bound 0)))
  let step := .lam (c "Nat") (.lam (le (n x) (add (.bound 0)))
    (a (c "Nat.le.step") [n x, add (.bound 1), .bound 0]))
  a (cu "Nat.rec" [0]) [motive, .app (c "Nat.le.refl") (n x), step,
    a (c "Nat.sub") [n y, n x]]

private def naturalWeaken : Term := .lam (c "Nat") (.lam (c "Nat") (.lam (le (succ (.bound 1)) (.bound 0))
 (a (c "Nat.le.rec") [succ (.bound 2),
  .lam (c "Nat") (.lam (le (succ (.bound 3)) (.bound 0)) (le (.bound 4) (.bound 1))),
  a (c "Nat.le.step") [.bound 2,.bound 2,.app (c "Nat.le.refl") (.bound 2)],
  .lam (c "Nat") (.lam (le (succ (.bound 3)) (.bound 0)) (.lam (le (.bound 4) (.bound 1))
    (a (c "Nat.le.step") [.bound 5,.bound 2,.bound 0]))),
  .bound 1,.bound 0])))
-- Surface biconditionals use two implications. A Bool operand denotes its
-- equality to true, the same proposition that a successful guard establishes.
example (p q : Prop) : ((p → q) ∧ (q → p)) ↔ (p ↔ q) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let held := a (cu "Eq" [1]) [c "Bool", c "Bool.true", c "Bool.true"]
  let forward := Term.pi held (c "True")
  let backward := Term.pi (c "True") held
  let forwardProof := Term.lam held (c "True.intro")
  let backwardProof := Term.lam (c "True") (a (cu "Eq.refl" [1]) [c "Bool", c "Bool.true"])
  let iffType := a (c "And") [forward, backward]
  let cases : List (String × Request × Bool) := [
    ("unit has its genuine singleton type", {term := cu "PUnit.unit" [1],type := cu "PUnit" [1]},true),
    ("a biconditional supplies both implications", {
      term := a (c "And.intro") [forward, backward, forwardProof, backwardProof], type := iffType}, true),
    ("one direction alone cannot certify a biconditional", {term := forwardProof, type := iffType}, false),
    ("unit is not a natural number", {term := cu "PUnit.unit" [1],type := c "Nat"},false),
    ("a natural number is not unit", {term := n 0,type := cu "PUnit" [1]},false),
    ("unit is not the True proof", {term := c "True.intro",type := cu "PUnit" [1]},false),
    ("unit retains its universe", {term := cu "PUnit.unit" [2],type := cu "PUnit" [1]},false),
    ("unit recursor computes its unique branch", {
      term := a (cu "PUnit.rec" [1,1]) [.lam (cu "PUnit" [1]) (c "Nat"),n 42,cu "PUnit.unit" [1]],
      type := c "Nat"},true),
    ("unit recursor checks its branch type", {
      term := a (cu "PUnit.rec" [1,1]) [.lam (cu "PUnit" [1]) (c "Nat"),c "Bool.true",cu "PUnit.unit" [1]],
      type := c "Nat"},false),
    ("strict natural comparison weakens by checked induction", {
      term := naturalWeaken,type := .pi (c "Nat") (.pi (c "Nat") (.pi (le (succ (.bound 1)) (.bound 0)) (le (.bound 2) (.bound 1))))}, true),
    ("natural weakening cannot strengthen its premise", {
      term := naturalWeaken,type := .pi (c "Nat") (.pi (c "Nat") (.pi (le (.bound 1) (.bound 0)) (le (succ (.bound 2)) (.bound 1))))}, false),
    ("natural weakening does not reverse the order", {
      term := naturalWeaken,type := .pi (c "Nat") (.pi (c "Nat") (.pi (le (succ (.bound 1)) (.bound 0)) (le (.bound 1) (.bound 2))))}, false),
    ("closed natural order across a wide gap", {
      term := numeralOrder 9 (2^64), type := le (n 9) (n (2^64))}, true),
    ("a truncated difference cannot prove a false order", {
      term := numeralOrder 43 8, type := le (n 43) (n 8)}, false),
    ("the empty proof match can produce a logical value", {
      term := .lam (c "False") (a (cu "False.elim" [1]) [c "Nat", .bound 0]),
      type := .pi (c "False") (c "Nat")}, true),
    ("a proof of True cannot eliminate False", {
      term := a (cu "False.elim" [1]) [c "Nat", c "True.intro"], type := c "Nat"}, false),
    ("polymorphic proof identity", {term := propId,type := propIdType}, true),
    ("logical type parameter identity", {term := typeId,type := typeIdType}, true),
    ("higher-order generic application", {term := applyValue,type := applyType},true),
    ("higher-order type arguments retain identity", {
      term := a applyValue [c "Nat",c "Bool",.lam (c "Nat") (c "Bool.true"),n 42],type := c "Bool"},true),
    ("higher-order value has the right domain", {
      term := a applyValue [c "Nat",c "Bool",.lam (c "Nat") (c "Bool.true"),c "Bool.false"],type := c "Bool"},false),
    ("logical type parameter cannot be chosen by its body", {
      term := .lam (.sort 1) (.lam (.bound 0) (n 42)),type := typeIdType},false),
    ("explicit logical type application", {
      term := a typeId [c "Nat", n 42],type := c "Nat"},true),
    ("logical type application checks the value", {
      term := a typeId [c "Bool", n 42],type := c "Bool"},false),
    ("False is not proved by True", {term := c "True.intro",type := c "False"}, false),
    ("unbound binder", {term := .bound 0,type := c "Nat"}, false),
    ("a sort is not its own type", {term := .sort 1,type := .sort 1}, false),
    ("checked declaration", {definitions := [{name := "id",type := propIdType,value := propId}], term := .app (.app (c "id") (c "True")) (c "True.intro"),type := c "True"}, true),
    ("unused false declaration", {definitions := [{name := "lie",type := c "False",value := c "True.intro"}], term := c "True.intro",type := c "True"}, false),
    ("recursive declaration is not an assumption", {definitions := [{name := "lie",type := c "False",value := c "lie"}], term := c "True.intro",type := c "True"}, false),
    ("unknown imported theorem is not authority", {term := c "sorryAx",type := c "False"}, false),
    ("dependent let substitution", {term := .letE (.sort 0) (c "True") (.lam (.bound 0) (.bound 0)), type := .pi (c "True") (c "True")}, true),
    ("bad let annotation", {term := .letE (c "False") (c "True.intro") (.bound 0),type := c "False"}, false)]
  for (name, request, expected) in cases do
    let result := check env request
    unless result.isOk == expected do
      throw (IO.userError s!"{name}: expected {expected}, got {repr result}")
  let unitCases := [0,1,2].flatMap fun u =>
    let unit := cu "PUnit" [u]
    let one := cu "PUnit.unit" [u]
    let unitEquality := a (cu "Eq" [u]) [unit,.bound 0,one]
    let singletonRefl := .lam unit (a (cu "Eq.refl" [u]) [unit,.bound 0])
    let reduce (major : Term) := a (cu "PUnit.rec" [1,u]) [.lam unit (c "Nat"),n 42,major]
    [(s!"unit singleton equality at universe {u}",
      {term := singletonRefl,type := .pi unit unitEquality : Request},true),
     (s!"unit constructor recursor at universe {u}",
      {term := refl (n 42),type := eq (reduce one) (n 42) : Request},true),
     (s!"unit neutral recursor at universe {u}",
      {term := .lam unit (refl (n 42)),type := .pi unit (eq (reduce (.bound 0)) (n 42)) : Request},u != 0)]
  for (name,request,expected) in unitCases do
    let result := check env request
    unless result.isOk == expected do
      throw (IO.userError s!"{name}: expected {expected}, got {repr result}")
  IO.println s!"{unitCases.length} actual-kernel unit universe/eta/recursor boundaries passed"
  -- A bounded unsigned snapshot contains its own range witness. Plain Nat
  -- and a snapshot checked at a different width cannot fill this type.
  let bounded (max : Nat) := Term.lam (c "Nat") (le (.bound 0) (n max))
  let snapTy (max : Nat) := a (cu "PSigma" [1,0]) [c "Nat",bounded max]
  let pack (max value : Nat) (h : Term) := a (cu "PSigma.mk" [1,0])
    [c "Nat",bounded max,n value,h]
  for bits in [8,16,32,64,128] do
    let max := 2^bits-1
    let reflLe := a (c "Nat.le.refl") [n max]
    for (value,ty,expected) in [(pack max max reflLe,snapTy max,true),
        (pack max (max+1) reflLe,snapTy max,false), (n max,snapTy max,false),
        (pack max max reflLe,snapTy (max+1),false)] do
      unless (check env {term := value, type := ty}).isOk == expected do
        throw (IO.userError s!"unsigned snapshot kernel boundary at width {bits}")
  -- A mutation can supply a new value of the same runtime type. Evidence
  -- about the old value may only construct a snapshot of the old value.
  let oldBound := le (.bound 1) (n 255)
  let signature := Term.pi (c "Nat") (.pi (c "Nat") (.pi oldBound (snapTy 255)))
  for (value,expected) in [(Term.bound 2,true),(.bound 1,false)] do
    let packed := a (cu "PSigma.mk" [1,0]) [c "Nat",bounded 255,value,.bound 0]
    let body := Term.lam (c "Nat") (.lam (c "Nat") (.lam oldBound packed))
    unless (check env {term := body, type := signature}).isOk == expected do
      throw (IO.userError "snapshot capture range evidence belongs to the value read")
  IO.println "22 checked unsigned snapshot range, capture and type boundaries passed"
  let beta := Term.lam (c "Nat") (eq (.bound 0) (.bound 0))
  let pairTy := a (cu "PSigma" [1,0]) [c "Nat",beta]
  let pair := a (cu "PSigma.mk" [1,0]) [c "Nat",beta,n 42,refl (n 42)]
  let first := a (cu "PSigma.fst" [1,0]) [c "Nat",beta,c "bundle"]
  let proof := a (cu "PSigma.snd" [1,0]) [c "Nat",beta,c "bundle"]
  let requests : List (Request × Bool) := [
    ({definitions := [{name := "bundle",type := pairTy,value := pair,opaqueBody := true}],term := proof,type := eq first first},true),
    ({term := a (c "Nat.le.refl") [n 42],type := a (c "Nat.le") [n 42,n 42]},true),
    ({term := a (c "Nat.le.refl") [n 42],type := a (c "Nat.le") [n 42,n 41]},false)]
  for (request,expected) in requests do
    unless (check env request).isOk == expected do
      throw (IO.userError "dependent bundle or order boundary failed")
  -- Selecting a member from checked implementation evidence preserves the
  -- member's declaration identity. It does not expose that member's body or
  -- identify a different declaration with the same implementation.
  let memberTy := Term.pi (c "Nat") (c "Nat")
  let memberBody := Term.lam (c "Nat") (.bound 0)
  let tail := Term.lam memberTy (c "True")
  let witnessTy := a (cu "PSigma" [1,0]) [memberTy,tail]
  let selected := a (cu "PSigma.fst" [1,0]) [memberTy,tail,c "witness"]
  let memberDefs : List Definition := [
    {name := "member",type := memberTy,value := memberBody,opaqueBody := true},
    {name := "other",type := memberTy,value := memberBody,opaqueBody := true},
    {name := "witness",type := witnessTy,
      value := a (cu "PSigma.mk" [1,0]) [memberTy,tail,c "member",c "True.intro"]}]
  let selectionCases : List (String × Request × Bool) := [
    ("dictionary selection preserves member identity", {
      definitions := memberDefs,
      term := a (cu "Eq.refl" [1]) [memberTy,c "member"],
      type := a (cu "Eq" [1]) [memberTy,selected,c "member"]},true),
    ("selection does not expose the selected body", {
      definitions := memberDefs,term := refl (n 4),
      type := eq (.app selected (n 4)) (n 4)},false),
    ("selection does not equate distinct opaque declarations", {
      definitions := memberDefs,
      term := a (cu "Eq.refl" [1]) [memberTy,c "other"],
      type := a (cu "Eq" [1]) [memberTy,selected,c "other"]},false)]
  for (name,request,expected) in selectionCases do
    unless (check env request).isOk == expected do
      throw (IO.userError s!"{name}: member identity boundary failed")
  IO.println s!"{selectionCases.length} checked member selection cases passed"
  -- Constructor discrimination is derived from Bool.rec and equality
  -- elimination; it needs no new theorem in the admitted prelude.
  let boolEq := fun x y => a (cu "Eq" [1]) [c "Bool",x,y]
  let disjoint := fun (leftTrue : Bool) (h : Term) =>
    let left := c (if leftTrue then "Bool.true" else "Bool.false")
    let right := c (if leftTrue then "Bool.false" else "Bool.true")
    let family := Term.lam (c "Bool") (a (cu "Bool.rec" [1])
      [.lam (c "Bool") (.sort 0),
       c (if leftTrue then "False" else "True"),
       c (if leftTrue then "True" else "False"),.bound 0])
    let motive := Term.lam (c "Bool") (.lam (boolEq left (.bound 0)) (.app family (.bound 1)))
    a (cu "Eq.rec" [0,1]) [c "Bool",left,motive,c "True.intro",right,h]
  for leftTrue in [false,true] do
    let left := c (if leftTrue then "Bool.true" else "Bool.false")
    let right := c (if leftTrue then "Bool.false" else "Bool.true")
    for (other,expected) in [(right,true),(left,false)] do
      let premise := boolEq left other
      let request : Request := {
        term := .lam premise (disjoint leftTrue (.bound 0)),type := .pi premise (c "False")}
      unless (check env request).isOk == expected do
        throw (IO.userError "Boolean discrimination boundary failed")
  IO.println "4 checked Boolean discrimination cases passed"
  -- Explicit opening needs no axiom or extension of Lean's kernel. Keep the
  -- function and its pointwise equation together in an opaque dependent pair.
  -- The pair's constructor checks the equation against the actual body.
  let fnTy := Term.pi (c "Nat") (c "Nat")
  let successor := Term.lam (c "Nat") (a (c "Nat.add") [.bound 0,n 1])
  let equation := Term.lam fnTy (.pi (c "Nat")
    (eq (.app (.bound 1) (.bound 0)) (a (c "Nat.add") [.bound 0,n 1])))
  let packageTy := a (cu "PSigma" [1,0]) [fnTy,equation]
  let equationProof := Term.lam (c "Nat") (refl (a (c "Nat.add") [.bound 0,n 1]))
  let packageValue := a (cu "PSigma.mk" [1,0]) [fnTy,equation,successor,equationProof]
  let definitions : List Definition := [
    {name := "opened",type := packageTy,value := packageValue,opaqueBody := true}]
  let fn := a (cu "PSigma.fst" [1,0]) [fnTy,equation,c "opened"]
  let law := a (cu "PSigma.snd" [1,0]) [fnTy,equation,c "opened"]
  let openingCases : List (String × Request × Bool) := [
    ("checked opening at one application", {
      definitions := definitions,
      term := .app law (n 4),type := eq (.app fn (n 4)) (n 5)},true),
    ("opening keeps the exact argument", {
      definitions := definitions,
      term := .app law (n 4),type := eq (.app fn (n 6)) (n 5)},false),
    ("signature alone does not open the body", {
      definitions := definitions,
      term := refl (n 5),type := eq (.app fn (n 4)) (n 5)},false),
    ("false opening equation is checked even when unused", {
      definitions := [{
        name := "opened",type := packageTy,
        value := a (cu "PSigma.mk" [1,0]) [fnTy,equation,
          .lam (c "Nat") (n 0),equationProof],opaqueBody := true}],
      term := c "True.intro",type := c "True"},false)]
  for (name,request,expected) in openingCases do
    unless (check env request).isOk == expected do
      throw (IO.userError s!"{name}: explicit opening boundary failed")
  -- A Prop-valued call exposes equality of propositions, not their truth.
  -- The returned equation is consumed by ordinary equality elimination.
  let predTy := Term.pi (c "Nat") (.sort 0)
  let predBody := Term.lam (c "Nat") (eq (.bound 0) (.bound 0))
  let propEq := fun x y => a (cu "Eq" [1]) [.sort 0,x,y]
  let predEquation := Term.lam predTy (.pi (c "Nat")
    (propEq (.app (.bound 1) (.bound 0)) (eq (.bound 0) (.bound 0))))
  let predPackageTy := a (cu "PSigma" [1,0]) [predTy,predEquation]
  let predProof := Term.lam (c "Nat")
    (a (cu "Eq.refl" [1]) [.sort 0,eq (.bound 0) (.bound 0)])
  let predPackageValue := a (cu "PSigma.mk" [1,0])
    [predTy,predEquation,predBody,predProof]
  let predDefs : List Definition := [
    {name := "predicate",type := predPackageTy,value := predPackageValue,opaqueBody := true}]
  let pred := a (cu "PSigma.fst" [1,0]) [predTy,predEquation,c "predicate"]
  let equation := .app (a (cu "PSigma.snd" [1,0])
    [predTy,predEquation,c "predicate"]) (n 4)
  let opaqueProp := Term.app pred (n 4)
  let expanded := eq (n 4) (n 4)
  let symmetryMotive := Term.lam (.sort 0) (.lam (propEq opaqueProp (.bound 0))
    (propEq (.bound 1) opaqueProp))
  let reversed := a (cu "Eq.rec" [0,1]) [.sort 0,opaqueProp,symmetryMotive,
    a (cu "Eq.refl" [1]) [.sort 0,opaqueProp],expanded,equation]
  let substMotive := Term.lam (.sort 0) (.lam (propEq expanded (.bound 0)) (.bound 1))
  let transported := a (cu "Eq.rec" [0,1]) [.sort 0,expanded,substMotive,
    refl (n 4),opaqueProp,reversed]
  let expressionCases : List (String × Request × Bool) := [
    ("unfold returns equality of propositions", {
      definitions := predDefs,term := equation,type := propEq opaqueProp expanded},true),
    ("unfold equation is not the asserted proposition", {
      definitions := predDefs,term := equation,type := opaqueProp},false),
    ("equation alone does not change conversion", {
      definitions := predDefs,term := refl (n 4),type := opaqueProp},false),
    ("ordinary symmetry reverses the equation", {
      definitions := predDefs,term := reversed,type := propEq expanded opaqueProp},true),
    ("ordinary substitution consumes proposition equality", {
      definitions := predDefs,term := transported,type := opaqueProp},true)]
  for (name,request,expected) in expressionCases do
    unless (check env request).isOk == expected do
      throw (IO.userError s!"{name}: proof-valued expression boundary failed")
  IO.println s!"{expressionCases.length} proof-valued unfolding/equality cases passed"
  IO.println s!"{openingCases.length} checked explicit opening cases passed"
  let logical : Proverb.Program := {logicalDefinitions := [{name := "identity",type := propIdType,value := propId}]}
  unless (Proverb.checkProgram logical (some env)).isOk do
    throw (IO.userError "core failed to admit checked logical definitions")
  if (Proverb.checkProgram logical).isOk then
    throw (IO.userError "core accepted logical definitions without a kernel environment")
  let forged := {logical with logicalDefinitions := [{name := "unused",type := c "False",value := c "True.intro"}]}
  if (Proverb.checkProgram forged (some env)).isOk then
    throw (IO.userError "core ignored an unused false logical definition")
  IO.println s!"{cases.length} Lean kernel boundary cases and 3 dependent bundle/order plus 3 core admission cases passed"
  IO.println (Lean.toJson cases[0]!.2.1).compress
