import Proverb.CoreSpec.RepresentationImage

open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open Proverb.CoreSpec.Kernel.Protection

private def named (name : String) : Ty := .named name [] [] []
private def word : Ty := .int 32 false false
private def header : StructDecl :=
  { name := "Header", fixedLayout := true, plain := true,
    fields := [("kind", .int 8 false false), ("id", word)] }

private def barriers (base : Program) : Bool := Id.run do
  let inspect := fun d m => record {base with structs := [d]} m (named "Header") (named "Header")
  unless inspect header none == some [] do return false
  let duties := {header with fields := [("tag",.bool), ("owner",named "Grant"),
                                       ("again",named "Grant")]}
  unless inspect duties none == some [(1,named "Grant"),(2,named "Grant")] do return false
  for d in [{header with plain := false}, {header with linear := true},
            {header with phantom := true}, {header with cAbi := true},
            {header with drop := some "empty"}, {header with fixedLayout := false},
            {header with sealed := some "vault"}] do
    if (inspect d none).isSome then return false
  unless inspect {header with sealed := some "vault"} (some "vault") == some [] do return false
  return true

private def introductions (base : Program) : Bool := Id.run do
  let sealedRecord := { header with fields := [("n",word),("seal",.tuple [] [])], sealed := some "vault" }
  let rec telescope (n : Nat) : Proverb.ProofKernel.Term :=
    match n with
    | 0 => .sort 0
    | k+1 => .pi (.sort 0) (telescope k)
  let relation : Proverb.ProofKernel.Definition :=
    {name := "foundation::mem::reinterprets", type := telescope 18,
     value := .constant "True" [], opaqueBody := true}
  let related := {relation with name := "foundation::mem::related"}
  let P := {base with structs := [sealedRecord], definitions := [relation,related]}
  let wrapper := { header with fields := [("payload",.array word (.lit 3))], coerceField := some 0 }
  let W := {base with structs := [wrapper]}
  unless countFactors W 64 (named "Header") == some ([3],none) do return false
  unless countFactors W 64 (.array word (.lit 0)) == some ([],none) do return false
  unless countFactors W 64 (.array (.tuple [] []) (.lit 3)) == some ([3],none) do return false
  unless countFactors W 64 (.array word (.lit 1)) != countFactors W 64 (named "Header") do return false
  -- A union of one payload counts as that payload, at a known type and
  -- at one that isn't. Two payloads have no common count.
  let slot := {base with enums := [
    {name := "Slot",typeParams := [{name := "T"}],union := true,fixedLayout := true,
     variants := [("Uninit",[]),("Init",[.param "T"])]},
    {name := "Either",typeParams := [{name := "T"}],union := true,fixedLayout := true,
     variants := [("L",[.param "T"]),("R",[.param "T"])]}]}
  let empty : Ty := (.array (.tuple [] []) (.lit 3) : Ty)
  let of (n : String) (t : Ty) : Ty := .named n [t] [] []
  for (t,u,ok) in [(of "Slot" empty,empty,true), (of "Slot" (.param "T"),.param "T",true),
      (of "Slot" (.param "T"),.param "U",false), (of "Either" empty,empty,false),
      (.array (of "Slot" empty) (.lit 2),.array empty (.lit 2),true),
      (.array (.param "T") (.param "N"),.array (.param "T") (.param "N"),true),
      (of "Slot" (.array word (.lit 3)),.array word (.lit 3),true),
      -- With bytes the extent fixes the count, whatever the parts are.
      (.tuple [word] [],.array word (.lit 1),true), (.tuple [] [],empty,false)] do
    unless keepsCount slot t u == ok do return false
  let K := logic P
  let dst := named "Header"
  let σ : Inst KTm KTy := {types := [("A",word),("B",dst)]}
  -- The public result retains its type. The only added fact requires
  -- the forward relation at the same arguments. Neither the public
  -- name nor an arbitrary definition of the private name suffices.
  let args := [KTm.var "x",KTm.var "y"]
  let goal := MatchParts.relation P MatchParts.sameParts word word args
  let same := KTy.ty goal
  let domain := MatchParts.relation P related.name word word args
  let extra := KTy.ty (.pi domain (eq (image P word) (.var "x") (.var "y")))
  for ds in [[], [{related with opaqueBody := false}], [{related with type := telescope 17}]] do
    let bad := logic {P with definitions := ds}
    if (bad.partsResult none [] σ same).isSome then return false
  let some (_,xs) := MatchParts.call goal [] | return false
  for i in [:16] do
    let forged := KTy.ty (apps (c MatchParts.sameParts) (xs.set i (c "wrong")))
    if (K.partsResult none [] σ forged).isSome then return false
  let quantified := MatchParts.relation P MatchParts.sameParts word word [.bound 0,.var "y"]
  let expected := MatchParts.relation P related.name word word [.bound 0,.var "y"]
  let some (.ty (.pi premise _)) := K.partsResult none [] σ (.ty (.pi (image P word) quantified))
    | return false
  unless premise == .pi (image P word) expected do return false
  let S : State KTm KTy := {}
  let label := "#parts.result.h"
  unless (S.givesScope K σ "h" same).logic == [("h",same),(label,extra)] do return false
  let old := (label,KTy.ty (c "True"))
  unless ((S.addLogic [old]).givesScope K σ "h" same).logic == [old,("h",same)] do return false
  -- Use an actual replay of the identity route under a quantifier.
  for (name,values) in [(MatchParts.takes,[KTm.bound 0]),(MatchParts.returns,[])] do
    let arity := 16 + values.length
    let decl := {relation with name, type := telescope arity}
    let Q := {P with definitions := [decl]}
    let L := logic Q
    let tail := MatchParts.relation Q name word word values
    let g := KTy.ty (.pi (image Q word) tail)
    let condition := L.partsEntry false none [] σ g
    if condition == g then return false
    let (.ty h, some (.ty (.pi premise conclusion))) := L.partsNeed σ g condition | return false
    unless KTy.ty h == g && KTy.ty premise == condition && conclusion == h.lift 1 0 do return false
    for ds in [[], [{decl with opaqueBody := false}], [{decl with type := telescope (arity-1)}]] do
      let bad := logic {Q with definitions := ds}
      unless bad.partsNeed σ g condition == (g,none) do return false
    let some (_,args) := MatchParts.call tail [] | return false
    let forged := KTy.ty (apps (c name) (args.set 0 (c "Bool")))
    unless L.partsNeed σ forged condition == (forged,none) do return false
  let goal := fun y => MatchParts.relation P "foundation::mem::reinterprets" word dst [.var "x",y]
  let p := goal (.var "y")
  if (K.imageIntro (some "client") [] σ (.ty p)).isSome then return false
  for ds in [[], [{relation with opaqueBody := false}], [{relation with type := telescope 17}]] do
    let changed := {P with definitions := ds}
    if ((logic changed).imageIntro (some "vault") [] σ (.ty p)).isSome then return false
  -- A private endpoint can be reached through two checked facts.
  let bridge := named "Middle"
  let first := MatchParts.relation P "foundation::mem::reinterprets" word bridge [.var "x",.var "mid"]
  let next := fun ty v => MatchParts.relation P "foundation::mem::reinterprets" ty dst [v,.var "y"]
  let compose := fun q => K.imageIntro (some "client") [("a",.ty first), ("b",.ty q)] σ (.ty p)
  let second := next bridge (.var "mid")
  unless compose second == some (.ty (.pi (andProp first second) (p.lift 1 0))) do return false
  if (compose (next bridge (.var "other"))).isSome then return false
  if (compose (next (named "Other") (.var "mid"))).isSome then return false
  let intro := K.imageIntro (some "vault") [] σ
  let some (.ty (.pi cond result)) := intro (.ty p) | return false
  unless cond == eq (image P word) (.var "x") (K.part (.var "y") (.field "n"))
      && result == p.lift 1 0 do return false
  let dom := image P dst
  let forallGoal := KTm.pi dom (goal (.bound 0))
  let some (.ty (.pi (.pi arg premise) whole)) := intro (.ty forallGoal) | return false
  unless arg == dom && whole == forallGoal.lift 1 0 &&
    premise == eq (image P word) (.var "x") (K.part (.bound 0) (.field "n")) do return false
  if (K.imageIntro (some "client") [] σ (.ty forallGoal)).isSome then return false
  -- The binder is about this witness, never a convenient alternative.
  if intro (.ty (goal (.var "z"))) == intro (.ty p) then return false
  let self := MatchParts.relation P "foundation::mem::reinterprets" dst dst [.var "x",.var "y"]
  let some (.ty (.pi openGoal _)) := intro (.ty self) | return false
  unless openGoal == eq (image P word) (K.part (.var "x") (.field "n")) (K.part (.var "y") (.field "n")) do return false
  let some (.ty (.pi closedGoal _)) := K.imageIntro (some "client") [] σ (.ty self) | return false
  unless closedGoal == eq (image P dst) (.var "x") (.var "y") do return false
  let some (_,args) := MatchParts.call p [] | return false
  let forged := apps (c "foundation::mem::reinterprets") (args.set 0 (c "Bool"))
  if (intro (.ty forged)).isSome then return false
  let protectedDecl := {sealedRecord with fields := [("n",word),("seal",.tuple [.tuple [] []] [])]}
  let Q := {P with structs := [protectedDecl]}
  let altered := MatchParts.relation Q "foundation::mem::reinterprets" word dst [.var "x",.var "y"]
  return ((logic Q).imageIntro (some "vault") [] σ (.ty altered)).isNone

private def loanBound (P : Program) : Bool := Id.run do
  let src : Ty := .slice (.array word (.lit 3))
  let dst : Ty := .slice word
  let σ : Inst KTm KTy := {types := [("A",src),("B",dst)],terms := [("p",.var "v")]}
  let goal := fun v => MatchParts.relation P MatchParts.takes src dst [v]
  let proper := goal (.var "v")
  let loan := (logic P).takesLoan
  return loan "p" "A" "B" σ (.ty proper) &&
    !loan "p" "A" "A" σ (.ty proper) &&
    !loan "p" "B" "B" σ (.ty proper) &&
    !loan "p" "A" "B" σ (.ty (goal (.var "other"))) &&
    !loan "p" "A" "B" σ (.ty (.pi (c "True") proper))

private def directional (base : Program) : Bool := Id.run do
  let byte : Ty := .int 8 false false
  let half : Ty := .int 16 false false
  let empty : Ty := .array byte (.lit 0)
  let plan := fun a b => projectFields id (fun t => (Storage.bytesOf base t).toOption) a b 0 0
  let ptr : Ty := .ptr byte
  unless fixedLeaf ptr && treatment ptr == .intact do return false
  unless plan [ptr] [ptr] == some [(ptr,ptr)] do return false
  for target in [[], [.ptr word], [word]] do
    if (plan [ptr] target).isSome then return false
  let lhs := [byte,byte,half,word]
  let rhs := [byte,word]
  unless plan lhs rhs == some [(byte,byte),(word,word)] do return false
  unless plan [word,byte] [word] == some [(word,word)] do return false
  unless plan [byte,empty,word] [byte,empty,word] ==
      some [(byte,byte),(empty,empty),(word,word)] do return false
  for (a,b) in [(rhs,lhs),([half,byte,word],rhs),([byte,empty,word],rhs),
                (rhs,[byte,empty,word]),([word,empty],[word])] do
    if (plan a b).isSome then return false
  return true

private def recordsNeedEvidence (base : Program) : Bool := Id.run do
  let arrayKey := fun t =>
    let d := {header with fields := [("prefix",t),("payload",word)]}
    let P := {base with structs := [d]}
    if layoutShape P 64 (named "Header") then fieldsOf P (named "Header") else none
  unless (arrayKey (.ptr word)).isSome &&
      arrayKey (.ptr word) != arrayKey (.ptr .bool) do return false
  let zero := arrayKey (.array word (.lit 0))
  unless zero.isSome && zero != arrayKey (.array (.int 8 false false) (.lit 0)) &&
    (arrayKey (.array (named "Unknown") (.lit 0))).isNone &&
    (arrayKey (.array (.array word (.lit 2)) (.lit 4))).isSome do return false
  let other := {header with name := "Other", fields := [("tag",.int 8 false false),("n",word)]}
  let check := fun d => MatchParts.compare {base with structs := [header,d]} none []
    (.slice (named "Header")) (.slice (named "Other"))
  -- Even identical field types do not assert a canonical relation.
  -- The client must actually construct both maps and prove their laws.
  if (check other).isSome then return false
  for d in [{other with sealed := some "vault"}, {other with drop := some "bye"},
            {other with fields := [("tag",.int 8 false false),("n",.int 32 true false)]},
            {other with fields := [("n",word),("tag",.int 8 false false)]}] do
    if (check d).isSome then return false
  return true

private def nested (base : Program) : Bool := Id.run do
  let decl (name : String) (ty : Ty) : StructDecl :=
    {name, fixedLayout := true, plain := true, coerceField := some 0,
     fields := [("n", ty), ("h", .logical (.ty (eq (image base ty) (.var "n") (.var "n"))) .plain)],
     proofs := ["h"]}
  let inner := named "Inner"
  let outer := named "Outer"
  let P := {base with structs := [decl "Inner" word, decl "Outer" inner]}
  let K := logic P
  let some step := MatchParts.compare P none [] word outer | return false
  -- The outer condition must be quantified over the proof just
  -- checked, never over an arbitrary value of Inner.
  let some (some built,[first,.pi required _]) :=
    MatchParts.conditions K P none false MatchParts.takes step word outer (some (.var "x"))
    | return false
  return first == required && built.binders.length == 2

private def bounds (base : Program) : Bool := Id.run do
  for width in [32,64] do
    let P := {base with pointerWidth? := some width}
    let huge : Ty := .array (.int 8 false false) (.lit (P.maxSize + 1))
    let missing : Ty := .array huge (.lit 0)
    -- Even though both the outer array and the variant payload have
    -- size zero, the inner layout invalidates the image.
    unless (Storage.bytesOf P missing).toOption == some (0,1) do return false
    if fitsAt P 4 missing || fitsAt P 4 huge then return false
    unless fitsAt P 4 (.array word (.lit 0)) do return false
    let alt : EnumDecl :=
      {name := "Alternate", fixedLayout := true, variants := [("Good", [word]), ("Bad", [missing])]}
    let good := {alt with variants := [("Good", [word]), ("Bad", [])]}
    unless fitsAt {P with enums := [good]} 6 (named "Alternate") do return false
    if fitsAt {P with enums := [alt]} 6 (named "Alternate") then return false
  return true

private def slotLayouts (base : Program) : Bool := Id.run do
  let slot : Ty → Ty := fun t => .named "std::heap::Slot" [t] [] []
  let byte : Ty := .int 8 false false
  let union : EnumDecl :=
    {name := "std::heap::Slot", union := true, fixedLayout := true,
     typeParams := [{name := "T"}], variants := [("Uninit",[]), ("Init",[.param "T"])]}
  let niche : EnumDecl := {name := "Niche", variants := [("None",[]), ("Some",[.ptr word])]}
  let tagged := {niche with name := "Tagged", variants := [("None",[]), ("Some",[word])]}
  -- The runtime field of Box is the pointer. Its grant has no bytes.
  let box : StructDecl := {name := "Box", fields := [("ptr", .ptr word)]}
  let padded : StructDecl := {name := "Padded", fields := [("b", byte), ("w", word)]}
  for width in [32,64] do
    let P := {base with pointerWidth? := some width, enums := [union,niche,tagged], structs := [box,padded]}
    let huge : Ty := .array byte (.lit (P.maxSize + 1))
    let types := [byte, word, .tuple [] [], .static word, named "Box", named "Niche",
      named "Tagged", named "Padded", .array word (.lit 3), slot word, huge]
    for t in types do
      let .ok dims := Storage.bytesOf P t | return false
      unless (Storage.bytesOf P (slot t)).toOption == some dims do return false
      unless fitsAt P 64 t == (t != huge) && fitsAt P 64 (slot t) == fitsAt P 64 t do return false
    unless (Storage.bytesOf P (named "Niche")).toOption == some (width/8,width/8) &&
      (Storage.bytesOf P (named "Tagged")).toOption == some (8,4) &&
      (Storage.bytesOf P (named "Padded")).toOption == some (8,4) do return false
    -- A stored tag must break the check.
    let changed := {P with enums := [{union with union := false}]}
    if (Storage.bytesOf changed (slot word)).toOption == some (4,4) then return false
  return true

private def samples : Bool := Id.run do
  unless select 0 [("ghost", .logical (.ty (c "Nat")) .plain)] == some [] do return false
  let mut seed := 187
  for n in [:1024] do
    let mut expected : List (Nat × Ty) := []
    let mut fields : List Field := []
    for i in [:n % 47] do
      -- Same sequence, cases and rejection positions as the Core Rust test.
      seed := (seed * 6364136223846793005 + 1) % 18446744073709551616
      let kind := (seed / 4294967296) % 17
      let t : Ty := match kind with
        | 0 => .bool
        | 1 => .char
        | 2 => named "Claim"
        | 3 => named "OneThread"
        | 4 => named "Grant"
        | 5 => .ptr (named "OneThread")
        | 6 => .array (named "Ticket") (.lit 0)
        | 7 => .param "T"
        | 8 => named "Ref"
        | 9 => named "Pinned"
        | 10 => named "Atomic"
        | 11 => named "Foreign"
        | 12 => named "Held"
        | 13 => named "RefMut"
        | 14 => named "DropGuard"
        | 15 => named "Linear"
        | _ => .tuple [named "Grant", named "Claim"] []
      fields := fields ++ [("f" ++ toString i,t)]
      if kind ≥ 2 then expected := expected ++ [(i,t)]
    unless select 0 fields == some expected do return false
    let bad := ("bad", CTy.externFn [] [] .bool)
    let cut := n % (fields.length + 1)
    if (select 0 (fields.take cut ++ [bad] ++ fields.drop cut)).isSome then return false
  return true

-- Exercise the interface matcher with syntax trees. These programs
-- are not admitted as libraries. The real library checks its proofs.
private def structuralInterface (base : Program) : Bool := Id.run do
  let witness : Proverb.ProofKernel.Ctor :=
    {name := "foundation::logical::Exists.Witness", type := PartsContract.witnessType}
  let ex : Proverb.ProofKernel.Inductive :=
    {name := "foundation::logical::Exists", params := 2, type := PartsContract.existsType,
     ctors := [witness]}
  for w in [32,64] do
    let ds : List Proverb.ProofKernel.Definition := (PartsContract.signature w).map fun (name,t,v) =>
      {name, type := t, value := v.getD (.sort 0), opaqueBody := v.isNone}
    let P := {base with pointerWidth? := some w, definitions := ds, inductives := [ex]}
    let σ : Inst KTm KTy := {types := [("A",word),("B",word)]}
    let goal := KTy.ty (MatchParts.relation P MatchParts.coerces word word [])
    let truth := KTy.ty (c "True")
    unless (logic P).partsNeed σ goal truth == (goal, some goal) do return false
    unless (logic P).partsNeed σ goal goal == (goal,none) do return false
    let counterfeit := fun (Q : Program) => (logic Q).partsNeed σ goal truth != (goal,none)
    if counterfeit {P with inductives := []} then return false
    if counterfeit {P with pointerWidth? := some (96 - w)} then return false
    for (d,i) in ds.zipIdx do
      if counterfeit {P with definitions := ds.set i {d with type := .sort 3}} then return false
      if !d.opaqueBody then
        if counterfeit {P with definitions := ds.set i {d with value := .sort 0}} then return false
    let .ty tail := goal | return false
    let some (_,xs) := MatchParts.call tail [] | return false
    unless MatchParts.known P [("h",goal)] false word word do return false
    for i in [:16] do
      let forged := KTy.ty (apps (c MatchParts.coerces) (xs.set i (c "wrong")))
      unless (logic P).partsNeed σ forged truth == (forged,none) do return false
      if MatchParts.known P [("h",forged)] false word word then return false
  return true

def main : IO UInt32 := do
  let env ← Proverb.ProofKernel.initial
  let P : Program := {env}
  unless barriers P do IO.println "FAIL nominal barriers"; return 1
  unless structuralInterface P do IO.println "FAIL structural contract"; return 1
  unless introductions P do IO.println "FAIL scoped image theorem"; return 1
  unless loanBound P do IO.println "FAIL loan origin"; return 1
  unless directional P do IO.println "FAIL directional padding"; return 1
  unless recordsNeedEvidence P do IO.println "FAIL record key"; return 1
  unless nested P do IO.println "FAIL nested proof witnesses"; return 1
  unless slotLayouts P do IO.println "FAIL slot layout or fit"; return 1
  unless bounds P do IO.println "FAIL recursive layout bounds"; return 1
  unless samples do IO.println "FAIL ordered occurrences"; return 1
  IO.println "ok: 32/64-bit recursive bounds, nominal barriers, nested proof witnesses, 1024 plans and 1024 refusals"
  return 0
