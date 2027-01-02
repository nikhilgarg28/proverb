import Reference.Place
import Reference.MacroBindings

/-! Typed fragments for the fixed-expression placement oracle. The fixtures
write out types and paths except in the final test of the table decoder.
They exercise the identities of binders, origins and uses independently
of any type inference or ownership checker. -/

namespace Reference.MacroPlaceTests
open Lean Reference.Place

private abbrev Fields := List (String × Json)
private def recd (s : String) (fs : Fields) : Json :=
  Json.mkObj [("s", s), ("f", Json.mkObj fs)]
private def tag (e c : String) (value : Json) : Json :=
  Json.mkObj [("e", e), ("c", c), ("v", value)]
private def named (e c : String) (fs : Fields) : Json :=
  Json.mkObj [("e", e), ("c", c), ("f", Json.mkObj fs)]
private def refId (n : String) (v : Json) : Json :=
  Json.mkObj [("n", n), ("v", v)]
private def node (i : Nat) := refId "NodeId" i
private def path (p : String) := refId "PathId" p
private def ty := Json.mkObj [("e", "Ty"), ("c", "bool")]
private def expr (i : Nat) (k : Json) (t := ty) : Json :=
  recd "Expr" [("kind", k), ("ty", t), ("node", node i), ("role", "runtime")]
private def decl (i : Nat) :=
  recd "LocalDecl" [("node", node i), ("ty", ty), ("name", "x"), ("mutable", false)]
private def readAt (i l : Nat) (mode := "copy") :=
  expr i (named "ExprKind" "use" [
    ("place", expr i (tag "ExprKind" "local" (localRef l))),
    ("mode", Json.mkObj [("e", "UseMode"), ("c", mode)])])
private def block (i : Nat) (tail : Json) (stmts : Array Json := #[]) :=
  recd "Block" [("node", node i), ("ty", ty), ("stmts", .arr stmts), ("tail", tail)]
private def binding (i l : Nat) (init : Json) (mode := "copy") :=
  let kind := named "PatKind" "bind" [("local", localRef l)]
  let pat := recd "Pat" [("node", node i), ("ty", ty), ("kind", kind)]
  let stmt := named "Stmt" "let" [("pat", pat), ("init", init)]
  expr i (tag "ExprKind" "block" (block i (readAt i l mode) #[stmt]))
private def call (i : Nat) (p : String) (args : Array Json) (more : Fields := []) :=
  let callee := recd "Callee" (("item", path p) :: more)
  expr i (named "ExprKind" "call" [("callee", callee), ("args", .arr args)])
private def tree (p : String) (body : Json) (extra : Fields := []) :=
  let x := recd "Param" [("local", localRef 0)]
  let f := recd "FnDecl" ([("params", .arr #[x]), ("locals", .arr #[decl 2, decl 3]),
    ("body", block 1 body)] ++ extra)
  recd "TypedDecl" [("path", path p), ("kind", tag "DeclKind" "fn" f)]
private def usingBody (body : Json) : Env := ⟨[("dep::m", tree "dep::m" body)]⟩
private def hole := readAt 2 0
private def invoke (a : Json) := call 42 "dep::m" #[a]
private def caller : St := { locals := #[decl 9, decl 10] }

private def check (name : String) (env : Env) (src expected : Json)
    (locals := caller.locals) : IO Unit := do
  match (walk env src).run caller with
  | .error err => throw <| IO.userError s!"{name}: {err}"
  | .ok (out, s) =>
    unless out == expected && s.locals == locals && s.opened.isEmpty do
      throw <| IO.userError s!"{name}: got {out}, {Json.arr s.locals}; expected {expected}, {Json.arr locals}"

private def refuse (name : String) (env : Env) (src : Json) (reason : String)
    (s := caller) : IO Unit := do
  match (walk env src).run s with
  | .error err => unless err == reason do throw <| IO.userError s!"{name}: {err}"
  | .ok _ => throw <| IO.userError s!"{name}: expected a refusal"

#eval show IO Unit from do
  let arg := readAt 11 0 "move"
  let lend := fun (i : Nat) (a : Json) => expr i (named "ExprKind" "borrow" [
    ("mode", Json.mkObj [("e", "Mode"), ("c", "shr")]), ("place", a)])
  let loc := expr 11 (tag "ExprKind" "local" (localRef 0))
  check "loan of splice" (usingBody (lend 2 hole)) (invoke arg) (lend 42 loc)
  check "loan of placed identity" (usingBody hole) (lend 7 (invoke arg)) (lend 7 loc)
  let value := expr 3 (tag "ExprKind" "block" (block 3 arg))
  check "loan of block" (usingBody (lend 2 hole)) (invoke value) (lend 42 value)
  let twice := usingBody (call 3 "dep::combine" #[hole, hole])
  -- The two moves must remain visible to the caller's ownership checker.
  check "repeated moves" twice (invoke arg) (call 42 "dep::combine" #[arg, arg])
  check "unused argument" (usingBody (call 2 "dep::empty" #[]))
    (invoke arg) (call 42 "dep::empty" #[])
  check "caller helper" (usingBody (call 2 "dep::helper" #[hole]))
    (invoke (call 17 "app::helper" #[])) (call 42 "dep::helper" #[call 17 "app::helper" #[]])
  check "template binder" (usingBody (binding 3 1 hole))
    (invoke arg) (binding 42 2 arg) (caller.locals.push (decl 42))
  check "argument binder" twice (invoke (binding 10 1 arg))
    (call 42 "dep::combine" #[binding 10 1 arg, binding 10 2 arg]) (caller.locals.push (decl 10))
  -- The second local has a type that reads the first. Both declarations
  -- and references in the argument must agree on the fresh local number.
  let proof := fun (l : Nat) => withFields (decl 11) [("ty", tag "Ty" "proof" (readAt 10 l))]
  let pair := fun (l h : Nat) => call 8 "app::pair" #[binding 10 l arg, binding 11 h arg]
  let input := { caller with locals := caller.locals.push (proof 1) }
  match (walk twice (invoke (pair 1 2))).run input with
  | .error err => throw <| IO.userError err
  | .ok (out, s) =>
    unless out == call 42 "dep::combine" #[pair 1 2, pair 3 4] &&
        s.locals == (input.locals.push (decl 10)).push (proof 3) do
      throw <| IO.userError "a repeated local's proof still names the first binder"
  check "nested calls" (usingBody hole) (invoke (invoke arg)) arg
  let proposition := fun (i l : Nat) =>
    let role := Json.mkObj [("e", "Role"), ("c", "prop")]
    let t := Json.mkObj [("e", "Ty"), ("c", "prop")]
    withFields (expr i (tag "ExprKind" "local" (localRef l)) t) [("role", role)]
  let ph := proposition 2 0
  let goal := proposition 12 1
  let obligations := usingBody (call 3 "dep::both" #[ph, ph])
  check "proposition with caller bindings" obligations (invoke goal)
    (call 42 "dep::both" #[goal, goal])
  refuse "runtime value as proposition" obligations (invoke arg)
    "a proposition splice without a proposition"
  for control in ["return", "try", "break", "continue"] do
    let jump := expr 17 (tag "ExprKind" control arg)
    check control (usingBody hole) (invoke jump) jump
  let loopBody := expr 2 (named "ExprKind" "loop" [("body", block 2 hole)])
  refuse "uncaptured exit" (usingBody loopBody) (invoke (expr 17 (tag "ExprKind" "break" arg)))
    "a caller exit under a template loop"
  let loopAt := fun (i : Nat) (l body : Json) =>
    expr i (named "ExprKind" "loop" [("label", l), ("body", block i body)])
  let jump := fun (k : String) (label : Json) => expr 17 (named "ExprKind" k [("label", label)])
  let tryAt := fun (i : Nat) (l body : Json) =>
    expr i (named "ExprKind" "tryBlock" [("label", l), ("body", block i body)])
  for i in [:64] do
    let l := Json.str s!"try {i}"
    check s!"separate try targets {i}" (usingBody (tryAt 2 l hole))
      (tryAt 4 l (invoke (jump "break" l)))
      (tryAt 4 "$macro_try_0" (tryAt 42 "$macro_try_1" (jump "break" "$macro_try_0")))
    check s!"implicit loop exit through try {i}" (usingBody hole)
      (loopAt 4 .null (tryAt 5 l (invoke (jump "break" .null))))
      (loopAt 4 "$macro_loop_0" (tryAt 5 "$macro_try_1" (jump "break" "$macro_loop_0")))
  for k in ["break", "continue"] do
    for l in [Json.null, .str "same"] do
      check s!"caller {k}" (usingBody (loopAt 2 l hole))
        (loopAt 4 l (invoke (jump k l)))
        (loopAt 4 "$macro_loop_0" (loopAt 42 "$macro_loop_1" (jump k "$macro_loop_0")))
    check s!"local {k}" (usingBody loopBody)
      (invoke (loopAt 5 .null (jump k .null)))
      (loopAt 42 "$macro_loop_0" (loopAt 5 "$macro_loop_1" (jump k "$macro_loop_1")))
  let one := usingBody hole
  let tight := { caller with useLimit := 3 }
  refuse "smaller than one use" one (invoke arg) "placement work budget exhausted"
    { tight with useLimit := 2 }
  refuse "repeated output" twice (invoke arg) "placement work budget exhausted" tight
  let outer := tree "dep::m" (call 4 "dep::inner" #[hole])
  let nested : Env := ⟨[("dep::m", outer), ("dep::inner", tree "dep::inner" hole)]⟩
  refuse "a nested template shares the limit" nested (invoke arg)
    "placement work budget exhausted" { caller with useLimit := 6 }
  match (walk nested (invoke arg)).run { caller with useLimit := 7 } with
  | .error err => throw <| IO.userError err
  | .ok (out, _) => unless out == arg do throw <| IO.userError "nested output"
  for n in [0, 1, 8, 64] do
    let src := call 7 "app::combine" ((Array.replicate n arg) ++ Array.replicate (n+1) (invoke arg))
    let expected := call 7 "app::combine" (Array.replicate (n+n+1) arg)
    match (walk one src).run tight with
    | .error err => throw <| IO.userError err
    | .ok (out, _) => unless out == expected do throw <| IO.userError "cross-use placement limit"
  refuse "cycle" (usingBody (invoke hole)) (invoke arg)
    "a macro whose template uses the macro itself"
  refuse "budget" twice (invoke arg) "comparison budget exhausted" { caller with fuel := some 4 }
  refuse "call evidence" (usingBody hole) (call 42 "dep::m" #[arg] [("agree", .arr #[arg])])
    "a call with agree"
  let withDeps := withFields (tree "dep::m" hole) [("opened_bodies", .arr #[path "dep::helper"])]
  refuse "preserve dependencies" ⟨[("dep::m", withDeps)]⟩ (invoke arg)
    "a template with entries in opened_bodies"

#eval show IO Unit from do
  let t := tag "Ty" "param" "T"
  let bound := recd "TraitRef" [("item", path "dep::Fits")]
  let requirement := Json.mkObj [("e", "ImplRef"), ("c", "bound"), ("t", .arr #[bound, t])]
  let evidence := named "ImplRef" "impl" [("path", path "app::FitsBool")]
  let apply := fun (i : Nat) (index proof a : Json) => call i "dep::fits" #[a]
    [("types", .arr #[index]), ("impls", .arr #[proof])]
  let param := recd "TyParam" [("name", "T"), ("bounds", .arr #[bound])]
  let m := tree "dep::m" (apply 3 t requirement hole) [("type_params", .arr #[param])]
  let arg := readAt 11 0
  let src := call 42 "dep::m" #[arg] [("types", .arr #[ty]), ("impls", .arr #[evidence])]
  check "type and bound" ⟨[("dep::m", m)]⟩ src (apply 42 ty evidence arg)
  let child := recd "TraitRef" [("item", path "dep::Child")]
  let parent := recd "TraitRef" [("item", path "dep::Parent")]
  let parents := fun b => if b == child then [parent] else if b == parent then [bound] else []
  let some slots := evidenceSlots parents #[child] | throw <| IO.userError "missing slots"
  let params := withFields param [("bounds", .arr slots)]
  let inherited := tree "dep::m" (apply 3 t requirement hole) [("type_params", .arr #[params])]
  let selected := #[child, parent].map fun b => named "ImplRef" "impl" [("path", b)]
  let args := [("types", Json.arr #[ty]), ("impls", Json.arr (selected.push evidence))]
  check "transitive evidence" ⟨[("dep::m", inherited)]⟩ (call 42 "dep::m" #[arg] args)
    (apply 42 ty evidence arg)
  -- An ordinary helper captures the evidence selected at its call. Substitute
  -- the caller's slots before interpreting the helper's own parameter names.
  let u := tag "Ty" "param" "U"
  let needU := requirement.setObjVal! "t" (.arr #[bound, u])
  let helper := tree "dep::helper" (apply 5 u needU hole)
    [("type_params", .arr #[withFields param [("name", "U")]])]
  let relay := fun proofs => tree "dep::m" (call 4 "dep::helper" #[hole]
    [("types", .arr #[t]), ("impls", .arr proofs)]) [("type_params", .arr #[params])]
  let chain := fun proofs => Env.mk [("dep::m", relay proofs), ("dep::helper", helper)]
  check "inherited helper evidence" (chain #[requirement]) (call 42 "dep::m" #[arg] args)
    (apply 42 ty evidence arg)
  refuse "missing helper evidence" (chain #[]) (call 42 "dep::m" #[arg] args)
    "a macro with a `where` clause"
  for n in [:64] do
    let chain := fun (k : Nat) => if k == n then [] else [k + 1, k + 1]
    unless evidenceSlots chain #[0] == some (Array.range (n+1)) do
      throw <| IO.userError "a duplicated parent changed evidence order"
  unless evidenceSlots parents #[child, bound] == some #[child, bound, parent] &&
      evidenceSlots parents #[child] 2 == none do
    throw <| IO.userError "written evidence or limit"
  let binder := tree "dep::m" (binding 2 1 hole "move") [("type_params", .arr #[param])]
  let move := readAt 11 0 "move"
  let useBinder := call 42 "dep::m" #[move] [("types", .arr #[ty]), ("impls", .arr #[evidence])]
  check "specialize just template reads" ⟨[("dep::m", binder)]⟩ useBinder
    (binding 42 2 move "placed") (caller.locals.push (decl 42))
  let tables : Tables := ⟨#["dep::m"], #[ty], #[arg]⟩
  let refs := Json.arr #[refId "PathId" 0, refId "TyId" 0, refId "TermId" 0]
  unless written tables refs == .arr #[path "dep::m", ty, arg] do
    throw <| IO.userError "declaration-local table lookup"

end Reference.MacroPlaceTests

namespace Reference.Place.Bindings

private def probes : Except Error (List Nat) := do
  let h : Handle := ⟨3, "item", some 7, false⟩
  let k : Handle := ⟨4, "item", none, false⟩
  let me : Handle := ⟨5, "self", some 11, true⟩
  let outer ← bind ⟨61, []⟩ me 11 true
  let first ← bind outer h 7
  let other ← bind first k 9
  let last ← bind (leave first other) h 7
  return [← resolve last h 7, ← resolve other h 7, ← resolve other k 9,
    ← resolve (leave outer last) me 11]

#guard probes.toOption == some [64, 62, 63, 61]

private def denied : Bool := Id.run do
  let h : Handle := ⟨4, "item", some 2, false⟩
  let outer : Scope := ⟨8, []⟩
  let .ok inner := bind outer h 2 | return false
  let .error .outside := resolve (leave outer inner) h 2 | return false
  let .error .outside := resolve inner {h with key := 5} 2 | return false
  let .error .wrongType := bind outer h 9 | return false
  let .error .wrongType := resolve inner h 9 | return false
  let .error .wrongPosition := bind outer h 2 true | return false
  return true

#guard denied

private def fragmentScope : Bool := Id.run do
  let h : Handle := ⟨9, "slot", some 1, false⟩
  let s : Scope := ⟨2, []⟩
  let .ok first := bind s h 1 | return false
  let next := finish .fragment s first
  let .ok 2 := resolve next h 1 | return false
  let .ok inner := bind next h 1 | return false
  let .ok 3 := resolve inner h 1 | return false
  let after := finish .nested next inner
  let .ok 2 := resolve after h 1 | return false
  return after.next == 4

#guard fragmentScope

private def writableScope : Bool := Id.run do
  let h : Handle := ⟨9, "slot", some 1, false⟩
  let .ok outer := bind ⟨5, []⟩ h 1 false true | return false
  let .ok 5 := projected outer h 1 [.ordinary] true | return false
  let .ok 5 := projected outer h 1 [.metadata] false | return false
  let .error .readOnly := projected outer h 1 [.metadata, .ordinary] true | return false
  let .ok inner := bind outer h 1 | return false
  let .ok 6 := resolve inner h 1 | return false
  let .error .readOnly := resolve inner h 1 true | return false
  let .ok 5 := resolve (leave outer inner) h 1 true | return false
  return true

#guard writableScope
end Reference.Place.Bindings

namespace Reference.Place
#guard placeElements 1 4 [(1, [2]), (1, []), (1, [3, 5]), (1, [7])] == some [2, 3, 5, 7]
#guard placeElements (α := Nat) 1 0 [(1, [])] == some []
#guard placeElements (α := Nat) 1 0 [(2, [])] == none
#guard placeElements 1 1 [(1, [2, 3])] == none
#guard placeElements 1 3 [(1, [2, 3])] == none
end Reference.Place

namespace Reference.Place
#guard arrayFromFragments 1 3 [[(1, 4), (1, 9)], [], [(1, 1)]] == some [4, 9, 1]
#guard arrayFromFragments 1 2 [[(1, 4), (2, 9)]] == none
#guard arrayFromFragments 1 2 [[(1, 4)], [], [(1, 9)]] == some [4, 9]
end Reference.Place

namespace Reference.Place
#guard tupleFromFragments (α := Nat) [] == ([], [])
#guard tupleFromFragments [[(1, 7)], [], [(2, 8), (1, 9)]] == ([1, 2, 1], [7, 8, 9])
#guard moveOpaque [(1, 2)] (1, 2) false == none
#guard moveOpaque [(1, 2)] (1, 2) true == some [(1, 2)]
#guard moveOpaque [(1, 2)] (3, 2) false == some [(3, 2), (1, 2)]
end Reference.Place
