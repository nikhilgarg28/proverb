import Lean
import Proverb.ProofKernel
/-!
Spike: proofs for derived implementations, written once as fragments and
assembled per type with no search. See README.md beside this file.

Run from `lean/`:  lake env lean ../spikes/macro-proofs/Spike.lean
-/
open Lean Meta Elab Command
open Proverb.ProofKernel (Definition Request)
abbrev KT := Proverb.ProofKernel.Term

/-! ## The fragments: what a derive macro's proof templates check to, once.
Each is a closed term over the proof kernel's fixed vocabulary. -/
namespace Frag

def Iff' (P Q : Prop) : Prop := And (P → Q) (Q → P)
def IsTrue (b : Bool) : Prop := @Eq Bool b Bool.true
noncomputable def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) Bool.false b a

theorem ff_ne_tt : @Eq Bool Bool.false Bool.true → False :=
  fun h => @Eq.rec Bool Bool.false (fun b _ => @Bool.rec (fun _ => Prop) True False b)
    True.intro Bool.true h

/-- `derive(PartialEq)`, no fields left: `true` iff the empty conjunction. -/
theorem eq_nil : Iff' (IsTrue Bool.true) True :=
  @And.intro (IsTrue Bool.true → True) (True → IsTrue Bool.true)
    (fun _ => True.intro) (fun _ => @Eq.refl Bool Bool.true)

/-- `derive(PartialEq)`, one more field: the field's law and the law of the
rest give the law of both. -/
theorem eq_step : ∀ (r rest : Bool) (P Q : Prop),
    Iff' (IsTrue r) P → Iff' (IsTrue rest) Q → Iff' (IsTrue (band r rest)) (And P Q) :=
  fun r rest P Q =>
    @Bool.rec (fun r => Iff' (IsTrue r) P → Iff' (IsTrue rest) Q →
        Iff' (IsTrue (band r rest)) (And P Q))
      (fun hp _ => @And.intro (IsTrue (band Bool.false rest) → And P Q) (And P Q → IsTrue (band Bool.false rest))
        (fun h => @False.elim (And P Q) (ff_ne_tt h))
        (fun pq => @And.right (IsTrue Bool.false → P) (P → IsTrue Bool.false) hp (@And.left P Q pq)))
      (fun hp hq => @And.intro (IsTrue (band Bool.true rest) → And P Q) (And P Q → IsTrue (band Bool.true rest))
        (fun h => @And.intro P Q
          (@And.left (IsTrue Bool.true → P) (P → IsTrue Bool.true) hp (@Eq.refl Bool Bool.true))
          (@And.left (IsTrue rest → Q) (Q → IsTrue rest) hq h))
        (fun pq => @And.right (IsTrue rest → Q) (Q → IsTrue rest) hq (@And.right P Q pq)))
      r

/-- `derive(Clone)`, one more field: a value built from a copy of the first
field and a copy of the rest is the value. The last step is the kernel's
eta rule for pairs. -/
theorem pair_ext : ∀ (A R : Type) (x : @PSigma A (fun _ => R)) (c : A) (r : R),
    @Eq A (@PSigma.fst A (fun _ => R) x) c → @Eq R (@PSigma.snd A (fun _ => R) x) r →
    @Eq (@PSigma A (fun _ => R)) x (@PSigma.mk A (fun _ => R) c r) :=
  fun A R x c r hc hr =>
    @Eq.rec A (@PSigma.fst A (fun _ => R) x)
      (fun c _ => @Eq (@PSigma A (fun _ => R)) x (@PSigma.mk A (fun _ => R) c r))
      (@Eq.rec R (@PSigma.snd A (fun _ => R) x)
        (fun r _ => @Eq (@PSigma A (fun _ => R)) x (@PSigma.mk A (fun _ => R) (@PSigma.fst A (fun _ => R) x) r))
        (@Eq.refl (@PSigma A (fun _ => R)) x) r hr)
      c hc

end Frag

/-! ## Lean terms to kernel terms -/

def fragNames : List Name :=
  [``Frag.Iff', ``Frag.IsTrue, ``Frag.band, ``Frag.ff_ne_tt, ``Frag.eq_nil, ``Frag.eq_step, ``Frag.pair_ext]

def kname (n : Name) : Except String String :=
  if fragNames.contains n then .ok ("mp." ++ (n.replacePrefix `Frag .anonymous).toString)
  else if Proverb.ProofKernel.primitives.contains n.toString then .ok n.toString
  else if n.getPrefix == `MPS then .ok ("mp.S." ++ n.getString!)
  else .error s!"not in the kernel vocabulary: {n}"

partial def toTerm : Expr → Except String KT
  | .sort u => match u.normalize.toNat with
    | some n => .ok (.sort n) | none => .error "universe is not a numeral"
  | .bvar i => .ok (.bound i)
  | .const n us => do
    let name ← kname n
    let levels ← us.mapM fun u => match u.normalize.toNat with
      | some n => pure n | none => throw "universe is not a numeral"
    -- an ordinary definition takes no universe arguments here
    return .constant name (if fragNames.contains n || n.getPrefix == `MPS then [] else levels)
  | .app f a => return .app (← toTerm f) (← toTerm a)
  | .lam _ d b _ => return .lam (← toTerm d) (← toTerm b)
  | .forallE _ d b _ => return .pi (← toTerm d) (← toTerm b)
  | .letE _ t v b _ => return .letE (← toTerm t) (← toTerm v) (← toTerm b)
  | .lit (.natVal n) => return .nat (toString n)
  | .mdata _ e => toTerm e
  | e => .error s!"unrepresented form: {e}"

def fragments : MetaM (List Definition) := fragNames.mapM fun n => do
  let info ← getConstInfo n
  let ty ← ofExcept (toTerm info.type |>.mapError (fun (e : String) => IO.userError s!"{n}: {e}"))
  let value ← ofExcept (toTerm (info.value! (allowOpaque := true)) |>.mapError (fun (e : String) => IO.userError s!"{n}: {e}"))
  return { name := (kname n).toOption.get!, type := ty, value }

/-! ## What the macro assembles for one type with `n` fields -/

/-- `derive(PartialEq)`: for results `r_i` and laws `h_i : r_i iff P_i`,
`r_1 && (r_2 && (.. && true))` iff `P_1 /\ (P_2 /\ (.. /\ True))`.
One `eq_step` a field; nothing is searched for. -/
partial def eqInstance (n : Nat) : MetaM (Expr × Expr) := do
  let bool := mkConst ``Bool
  let rec binders (i : Nat) (rs ps hs : Array Expr) (k : Array Expr → Array Expr → Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) :=
    if i == n then k rs ps hs else
    withLocalDeclD (Name.mkSimple s!"r{i}") bool fun r =>
    withLocalDeclD (Name.mkSimple s!"P{i}") (mkSort 0) fun p =>
    withLocalDeclD (Name.mkSimple s!"h{i}") (mkApp2 (mkConst ``Frag.Iff') (mkApp (mkConst ``Frag.IsTrue) r) p) fun h =>
    binders (i+1) (rs.push r) (ps.push p) (hs.push h) k
  binders 0 #[] #[] #[] fun rs ps hs => do
    let mut res := mkConst ``Bool.true
    let mut prop := mkConst ``True
    let mut proof := mkConst ``Frag.eq_nil
    for j in [0:n] do
      let i := n - 1 - j
      proof := mkAppN (mkConst ``Frag.eq_step) #[rs[i]!, res, ps[i]!, prop, hs[i]!, proof]
      res := mkApp2 (mkConst ``Frag.band) rs[i]! res
      prop := mkApp2 (mkConst ``And) ps[i]! prop
    let goal := mkApp2 (mkConst ``Frag.Iff') (mkApp (mkConst ``Frag.IsTrue) res) prop
    let xs := (Array.range n).foldl (fun acc i => acc ++ #[rs[i]!, ps[i]!, hs[i]!]) #[]
    return (← mkLambdaFVars xs proof, ← mkForallFVars xs goal)

/-- `derive(Clone)`: the snapshot type is the compiler's nested pair ending
in the type's marker; copies `c_i` equal to the fields of `x` give a value
equal to `x`. One `pair_ext` a field, and the kernel's eta rules at the
marker. -/
partial def cloneInstance (n : Nat) : MetaM (Expr × Expr) := do
  let type := mkSort 1
  let u1 := Level.succ .zero
  let tag := mkApp3 (mkConst ``Eq [u1]) (mkConst ``Nat) (mkRawNatLit 7) (mkRawNatLit 7)
  let unit := mkConst ``PUnit [u1]
  let markerTy := mkForall `t .default tag unit
  let markerVal := mkLambda `t .default tag (mkConst ``PUnit.unit [u1])
  let rec tys (i : Nat) (as : Array Expr) (k : Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) :=
    if i == n then k as else
    withLocalDeclD (Name.mkSimple s!"A{i}") type fun a => tys (i+1) (as.push a) k
  tys 0 #[] fun as => do
    -- rests[i] = the type of fields i.. and the marker
    let mut rests : Array Expr := #[markerTy]
    for j in [0:n] do
      let i := n - 1 - j
      let fam := mkLambda `_ .default as[i]! rests[0]!
      rests := #[mkApp2 (mkConst ``PSigma [u1, u1]) as[i]! fam] ++ rests
    let s := rests[0]!
    withLocalDeclD `x s fun x => do
    -- parts[i] = x with i fields skipped
    let mut parts : Array Expr := #[x]
    for i in [0:n] do
      let fam := mkLambda `_ .default as[i]! rests[i+1]!
      parts := parts.push (mkAppN (mkConst ``PSigma.snd [u1, u1]) #[as[i]!, fam, parts[i]!])
    let rec copies (i : Nat) (cs hs : Array Expr) (k : Array Expr → Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) :=
      if i == n then k cs hs else
      withLocalDeclD (Name.mkSimple s!"c{i}") as[i]! fun c =>
      let fam := mkLambda `_ .default as[i]! rests[i+1]!
      let field := mkAppN (mkConst ``PSigma.fst [u1, u1]) #[as[i]!, fam, parts[i]!]
      withLocalDeclD (Name.mkSimple s!"h{i}") (mkApp3 (mkConst ``Eq [u1]) as[i]! field c) fun h =>
      copies (i+1) (cs.push c) (hs.push h) k
    copies 0 #[] #[] fun cs hs => do
      -- the tail: the marker the constructor writes equals the marker of x
      let mut value := markerVal
      let mut proof := mkApp2 (mkConst ``Eq.refl [u1]) markerTy parts[n]!
      for j in [0:n] do
        let i := n - 1 - j
        let fam := mkLambda `_ .default as[i]! rests[i+1]!
        proof := mkAppN (mkConst ``Frag.pair_ext) #[as[i]!, rests[i+1]!, parts[i]!, cs[i]!, value, hs[i]!, proof]
        value := mkAppN (mkConst ``PSigma.mk [u1, u1]) #[as[i]!, fam, cs[i]!, value]
      let goal := mkApp3 (mkConst ``Eq [u1]) s x value
      let xs := as ++ #[x] ++ (Array.range n).foldl (fun acc i => acc ++ #[cs[i]!, hs[i]!]) #[]
      return (← mkLambdaFVars xs proof, ← mkForallFVars xs goal)


/-! ## The same two, with nothing written twice

A term in which each field's step repeats the type of the rest grows with
the square or the cube of the number of fields. Here the assembler names
what repeats: the type of each tail is one definition for the struct, and
each partial result is bound once with `let`. -/

/-- `derive(PartialEq)` with each partial result and conjunction bound once. -/
partial def eqShared (n : Nat) : MetaM (Expr × Expr) := do
  let bool := mkConst ``Bool
  let rec binders (i : Nat) (rs ps hs : Array Expr) (k : Array Expr → Array Expr → Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) :=
    if i == n then k rs ps hs else
    withLocalDeclD (Name.mkSimple s!"r{i}") bool fun r =>
    withLocalDeclD (Name.mkSimple s!"P{i}") (mkSort 0) fun p =>
    withLocalDeclD (Name.mkSimple s!"h{i}") (mkApp2 (mkConst ``Frag.Iff') (mkApp (mkConst ``Frag.IsTrue) r) p) fun h =>
    binders (i+1) (rs.push r) (ps.push p) (hs.push h) k
  binders 0 #[] #[] #[] fun rs ps hs => do
    let xs := (Array.range n).foldl (fun acc i => acc ++ #[rs[i]!, ps[i]!, hs[i]!]) #[]
    let mut res := mkConst ``Bool.true
    let mut prop := mkConst ``True
    for j in [0:n] do
      let i := n - 1 - j
      res := mkApp2 (mkConst ``Frag.band) rs[i]! res
      prop := mkApp2 (mkConst ``And) ps[i]! prop
    let goal := mkApp2 (mkConst ``Frag.Iff') (mkApp (mkConst ``Frag.IsTrue) res) prop
    let rec steps (j : Nat) (res prop proof : Expr) (lets : Array Expr) : MetaM (Expr × Expr) := do
      if j == n then return (← mkLambdaFVars xs (← mkLetFVars lets proof), ← mkForallFVars xs goal)
      let i := n - 1 - j
      withLetDecl (Name.mkSimple s!"res{i}") bool (mkApp2 (mkConst ``Frag.band) rs[i]! res) fun res' =>
      withLetDecl (Name.mkSimple s!"Q{i}") (mkSort 0) (mkApp2 (mkConst ``And) ps[i]! prop) fun prop' =>
      withLetDecl (Name.mkSimple s!"p{i}") (mkApp2 (mkConst ``Frag.Iff') (mkApp (mkConst ``Frag.IsTrue) res') prop')
        (mkAppN (mkConst ``Frag.eq_step) #[rs[i]!, res, ps[i]!, prop, hs[i]!, proof]) fun proof' =>
      steps (j+1) res' prop' proof' (lets ++ #[res', prop', proof'])
    steps 0 (mkConst ``Bool.true) (mkConst ``True) (mkConst ``Frag.eq_nil) #[]

/-- `derive(Clone)` for a struct of `n` fields of type `Nat`: the tail
types are the struct's own definitions `mp.S.t<i>`, returned first. -/
partial def cloneShared (n : Nat) : MetaM (List Definition × Expr × Expr) := do
  let u1 := Level.succ .zero
  let tag := mkApp3 (mkConst ``Eq [u1]) (mkConst ``Nat) (mkRawNatLit 7) (mkRawNatLit 7)
  let markerTy := mkForall `t .default tag (mkConst ``PUnit [u1])
  let markerVal := mkLambda `t .default tag (mkConst ``PUnit.unit [u1])
  let a := mkConst ``Nat
  let t (i : Nat) : Expr := mkConst (Name.mkStr `MPS s!"t{i}")
  let fam (i : Nat) : Expr := mkLambda `_ .default a (t (i+1))
  let mut defs : List Definition := []
  for j in [0:n+1] do
    let i := n - j
    let value := if i == n then markerTy else mkApp2 (mkConst ``PSigma [u1, u1]) a (fam i)
    defs := defs ++ [{ name := s!"mp.S.t{i}", type := .sort 1, value := ← ofExcept ((toTerm value).mapError IO.userError) }]
  withLocalDeclD `x (t 0) fun x => do
  let rec copies (i : Nat) (part : Expr) (parts cs hs lets : Array Expr)
      (k : Array Expr → Array Expr → Array Expr → Array Expr → MetaM (List Definition × Expr × Expr)) :
      MetaM (List Definition × Expr × Expr) :=
    if i == n then k (parts.push part) cs hs lets else
    withLocalDeclD (Name.mkSimple s!"c{i}") a fun c =>
    withLocalDeclD (Name.mkSimple s!"h{i}") (mkApp3 (mkConst ``Eq [u1]) a (mkAppN (mkConst ``PSigma.fst [u1, u1]) #[a, fam i, part]) c) fun h =>
    withLetDecl (Name.mkSimple s!"x{i+1}") (t (i+1)) (mkAppN (mkConst ``PSigma.snd [u1, u1]) #[a, fam i, part]) fun next =>
    copies (i+1) next (parts.push part) (cs.push c) (hs.push h) (lets ++ #[c, h, next]) k
  copies 0 x #[] #[] #[] #[] fun parts cs hs binders => do
    let mut whole := markerVal
    for j in [0:n] do
      let i := n - 1 - j
      whole := mkAppN (mkConst ``PSigma.mk [u1, u1]) #[a, fam i, cs[i]!, whole]
    let goalBinders := #[x] ++ binders
    let goal := mkApp3 (mkConst ``Eq [u1]) (t 0) x whole
    let rec steps (j : Nat) (value proof : Expr) (lets : Array Expr) : MetaM (List Definition × Expr × Expr) := do
      if j == n then
        return (defs, ← mkLambdaFVars goalBinders (← mkLetFVars lets proof), ← mkForallFVars goalBinders goal)
      let i := n - 1 - j
      withLetDecl (Name.mkSimple s!"v{i}") (t i) (mkAppN (mkConst ``PSigma.mk [u1, u1]) #[a, fam i, cs[i]!, value]) fun value' =>
      withLetDecl (Name.mkSimple s!"q{i}") (mkApp3 (mkConst ``Eq [u1]) (t i) parts[i]! value')
        (mkAppN (mkConst ``Frag.pair_ext) #[a, t (i+1), parts[i]!, cs[i]!, value, hs[i]!, proof]) fun proof' =>
      steps (j+1) value' proof' (lets ++ #[value', proof'])
    steps 0 markerVal (mkApp2 (mkConst ``Eq.refl [u1]) (t n) parts[n]!) #[]

/-- The same proof with every fragment written out where it is used: what
is checked for each type when nothing is checked once. -/
partial def inlined (e : Expr) : MetaM Expr := do
  let proofs := [``Frag.ff_ne_tt, ``Frag.eq_nil, ``Frag.eq_step, ``Frag.pair_ext]
  let rec go (fuel : Nat) (e : Expr) : MetaM Expr := do
    if fuel == 0 then return e
    let e' ← Core.transform e (pre := fun e => do
      match e with
      | .const n _ => if proofs.contains n then return .done ((← getConstInfo n).value! (allowOpaque := true)) else return .continue
      | _ => return .continue)
    if e' == e then return e else go (fuel - 1) e'
  go 4 e

partial def size (t : KT) : Nat := match t with
  | .app f a => size f + size a + 1
  | .lam d b | .pi d b => size d + size b + 1
  | .letE a v b => size a + size v + size b + 1
  | _ => 1

/-- Every `let` replaced by its value. -/
def unlet (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    if e.isLet then return .visit (e.letBody!.instantiate1 e.letValue!) else return .continue)

/-- A term in prefix form, one token a node, for the Rust harness. -/
partial def enc (t : KT) (acc : Array String) : Array String := match t with
  | .sort u => acc.push s!"S {u}"
  | .bound i => acc.push s!"B {i}"
  | .constant n us => acc.push s!"C {n} {us.length}{us.foldl (fun s u => s ++ s!" {u}") ""}"
  | .app f a => enc a (enc f (acc.push "A"))
  | .lam d b => enc b (enc d (acc.push "L"))
  | .pi d b => enc b (enc d (acc.push "P"))
  | .letE a v b => enc b (enc v (enc a (acc.push "E")))
  | .nat n => acc.push s!"N {n}"
def line (t : KT) : String := " ".intercalate (enc t #[]).toList
def defLines (d : Definition) : String := s!"D {d.name}\n{line d.type}\n{line d.value}\n"

def timeCheck (env : Environment) (r : Request) (reps : Nat) : IO (Except String Unit × Float) := do
  let mut verdict := Except.ok ()
  let start ← IO.monoNanosNow
  for i in [0:reps] do
    -- vary the request so the check is not shared between rounds
    let r' := { r with definitions := r.definitions ++ [{ name := s!"mp.round{i}", type := .constant "Nat" [], value := .nat (toString i) }] }
    verdict := Proverb.ProofKernel.check env r'
    if let .error _ := verdict then break
  let stop ← IO.monoNanosNow
  return (verdict, (stop - start).toFloat / reps.toFloat / 1000.0)

def spike : MetaM Unit := do
  let env ← getEnv
  let defs ← fragments
  let trivial : Request := { definitions := defs, term := .nat "0", type := .constant "Nat" [] }
  let (v0, base) ← timeCheck env trivial 200
  IO.println s!"fragments: {defs.length} definitions, {defs.foldl (fun n d => n + size d.type + size d.value) 0} nodes, Lean kernel {v0.isOk}, {base} us to admit all of them"
  let mut out := String.join (defs.map defLines)
  for (kind, build) in [("eq", eqInstance), ("clone", cloneInstance)] do
    for n in [1, 2, 4, 8, 16] do
      let (proof, goal) ← build n
      let term ← ofExcept ((toTerm proof).mapError IO.userError)
      let type ← ofExcept ((toTerm goal).mapError IO.userError)
      let req : Request := { definitions := defs, term, type }
      let (v, us) ← timeCheck env req 50
      let proofIn ← inlined proof
      let termIn ← ofExcept ((toTerm proofIn).mapError IO.userError)
      let reqIn : Request := { definitions := defs, term := termIn, type }
      let (vIn, usIn) ← timeCheck env reqIn 50
      IO.println s!"{kind} n={n}: assembled {size term} nodes, goal {size type} nodes, Lean kernel {v.isOk} {us - base} us | fragments written out {size termIn} nodes, {vIn.isOk} {usIn - base} us"
      if let .error e := v then IO.println s!"  error: {e}"
      out := out ++ s!"I {kind} {n} 0 1\n{line type}\n{line term}\n{line termIn}\n"
  for n in [1, 2, 4, 8, 16, 32, 64, 128] do
    let (proof, goal) ← eqShared n
    let term ← ofExcept ((toTerm proof).mapError IO.userError)
    let type ← ofExcept ((toTerm goal).mapError IO.userError)
    let (v, us) ← timeCheck env { definitions := defs, term, type } 50
    IO.println s!"eq-shared n={n}: assembled {size term} nodes, goal {size type} nodes, Lean kernel {v.isOk} {us - base} us"
    out := out ++ s!"I eq-shared {n} 0 0\n{line type}\n{line term}\n"
  for n in [1, 2, 4, 8, 16, 32, 64, 128] do
    let (extra, proof, goal) ← cloneShared n
    let term ← ofExcept ((toTerm proof).mapError IO.userError)
    let type ← ofExcept ((toTerm goal).mapError IO.userError)
    let (v, us) ← timeCheck env { definitions := defs ++ extra, term, type } 50
    IO.println s!"clone-shared n={n}: {extra.length} definitions for the struct, assembled {size term} nodes, goal {size type} nodes, Lean kernel {v.isOk} {us - base} us"
    if let .error e := v then IO.println s!"  error: {e}"
    out := out ++ s!"I clone-shared {n} {extra.length} 0\n{String.join (extra.map defLines)}{line type}\n{line term}\n"
    if n <= 64 then
      let term' ← ofExcept ((toTerm (← unlet proof)).mapError IO.userError)
      let type' ← ofExcept ((toTerm (← unlet goal)).mapError IO.userError)
      let (v', us') ← timeCheck env { definitions := defs ++ extra, term := term', type := type' } 50
      IO.println s!"clone-named n={n}: assembled {size term'} nodes, goal {size type'} nodes, Lean kernel {v'.isOk} {us' - base} us"
      out := out ++ s!"I clone-named {n} {extra.length} 0\n{String.join (extra.map defLines)}{line type'}\n{line term'}\n"
  -- a wrong assembly must be rejected: the laws of two fields swapped
  let (proof, goal) ← eqInstance 2
  let bad := proof.replace fun e => if e.isBVar && e.bvarIdx! == 3 then some (mkBVar 0) else none
  let badReq : Request := { definitions := defs, term := ← ofExcept ((toTerm bad).mapError IO.userError), type := ← ofExcept ((toTerm goal).mapError IO.userError) }
  IO.println s!"swapped laws rejected by the Lean kernel: {!(Proverb.ProofKernel.check env badReq).isOk}"
  out := out ++ s!"X\n{line badReq.type}\n{line badReq.term}\n"
  IO.FS.writeFile "../spikes/macro-proofs/requests.txt" out

set_option maxHeartbeats 0 in
#eval spike
