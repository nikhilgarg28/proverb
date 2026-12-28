import Reference.Validity.ConstPattern
import Reference.Fixture
import Reference.Resolve

/-! Exercise the scoped judgment on resolved implementation heads. Check
the extracted site count even on rejections and the exact binder order on
success, so losing a head or a const argument cannot silently pass. -/
namespace Reference.ConstDispatchTests
open Validity.ConstDispatch

-- plumbing: read the program from the actual package fixture
private def program (json : String) : Except String String := do
  let files ← (← Lean.Json.parse json).getObjVal? "files"
  files.getObjValAs? String "app/src/main.prvb"

-- plumbing: parse and resolve the same file used to construct the world
private def resolve (src : String) : Except String Types.TFile := do
  let f ← parseFixture "main.prvb" src
  let (results, gaps) := Resolve.resolveAll #[⟨"app", false, #[f]⟩] #[]
  unless gaps.isEmpty do throw s!"resolution gaps {repr gaps}"
  let #[r] := results | throw "expected one resolved file"
  unless r.errors.isEmpty do throw s!"resolution errors {repr r.errors}"
  let names := r.uses.foldl (fun m (t, d) => m.insert t (Types.RDef.parse d)) ({} : Std.HashMap Nat Types.RDef)
  return {pkg := r.pkg, path := r.path, standard := false, src := f, names}

-- spec: gen.impl.const
private def heads (src : String) : Except String (List (Nat × Option (List String))) := do
  let f ← resolve src
  let w := Types.build #[f]
  let impls := (f.src.nodes 0).toList.filter fun n => f.src.kind n == "ImplItem"
  impls.mapM fun n => do
    let sites := Types.headCountSites w 0 n
    match (sourceStage f n).check sites with
    | .ok none => throw "implementation bypassed admission"
    | .ok (some ids) => return (sites.length, some (ids.map f.src.text))
    | .error () => return (sites.length, none)

/-- These package fixtures have a single trait, Name, and each receiver is
an array with a primitive element type. Retain declaration identity so the
overlap case reaches the pairwise check after both admissions succeed. -/
-- spec: gen.impl.const gen.impl.coherence
private def arrays (src : String) : Except String Bool := do
  let f ← resolve src
  let impls := (f.src.nodes 0).toList.filter fun n => f.src.kind n == "ImplItem"
  unless impls.length == 2 do throw "expected two implementations"
  let rows ← impls.mapM fun n => do
    let some tr := f.src.child n "PathType" | throw "trait missing"
    unless f.src.text tr == "Name" do throw "unexpected trait"
    let some receiver := f.src.child n "ArrayType" | throw "expected array receiver"
    let #[element, size] := f.src.nodes receiver | throw "expected element and length"
    let head := Validity.ConstPattern.array (f.src.text element) (occurrence f size)
    let .ok (_, [_]) := Validity.ConstPattern.admit f.src n head | throw "individual admission failed"
    pure (⟨f.src, n, head, head⟩ : Validity.ConstPattern.Declaration)
  return (Validity.ConstPattern.registryStage.check rows).isOk

/-- Both decided no-specialization examples have two implementations
of a single trait. An omitted declaration would mask the conflict. -/
-- spec: gen.impl.no-specialization gen.impl.coherence
private def precedence (src : String) (conflict : Bool) : Except String Unit := do
  let f ← resolve src
  let w := Types.build #[f]
  let #[a,b] := (f.src.nodes 0).filter (fun n => f.src.kind n == "ImplItem")
    | throw "expected two written implementations"
  let (rows, skipped) := Types.implementationHeads w
  let #[first, second] := rows | throw "failed to resolve both heads"
  unless skipped.isEmpty && first.node == a && second.node == b && first.traitId == second.traitId do
    throw "wrong implementation family"
  let (errors, gaps) := Types.coherenceErrors w
  let expected := if conflict then #[(0,b)] else #[]
  unless gaps.isEmpty && errors == expected do
    throw s!"expected conflicts {repr expected}, got {repr errors}"

-- plumbing: compare each scoped judgment with its decided example
private def fixtures : Except String Unit := do
  precedence (include_str "../../litmus/gen-impl/two-types.accept.prvb") false
  precedence (include_str "../../litmus/gen-impl/overlapping.reject.prvb") true
  precedence "struct Wrap<T> { v: T } trait Tag {} impl Tag for Wrap<u32> {} impl<T> Tag for Wrap<T> {}" true
  let yes ← program (include_str "../../litmus-packages/constants/impl-every-value.accept.json")
  let no ← program (include_str "../../litmus-packages/constants/impl-one-value.reject.json")
  let clash ← program (include_str "../../litmus-packages/constants/impl-overlap.reject.json")
  unless ← arrays yes do throw "distinct element types overlap"
  if ← arrays clash then throw "renaming a length separated overlapping declarations"
  let cases : List (String × List (Nat × Option (List String))) := [
    (yes, [(1, some ["N"]), (1, some ["N"])]),
    (no, [(1, none)]),
    ("struct Tag<const N: usize> {} impl Tag<1> { fn one(&self) {} }", [(1, none)]),
    ("struct Grid<const R: usize, const C: usize> {} impl<const N: usize> Grid<N, N> {}",
      [(2, some ["N", "N"])]),
    ("struct Grid<const R: usize, const C: usize> {} impl<const N: usize> Grid<N, 4> {}",
      [(2, none)]),
    ("trait T<const K: usize> {} impl<const N: usize> T<N> for [u8; N] {}", [(2, some ["N", "N"])]),
    ("trait T<const K: usize> {} impl<const N: usize, const M: usize> T<N> for [u8; M] {}",
      [(2, some ["M", "N"])]),
    ("struct Tag<const N: usize> {} impl<const A: usize> Tag<A> {}", [(1, some ["A"])])]
  for (src, expected) in cases do
    let actual ← heads src
    unless actual == expected do throw s!"{src}: expected {repr expected}, got {repr actual}"
  let f ← resolve "struct Tag<const N: usize> {} fn one(t: &Tag<1>) {}"
  let some fn := (f.src.nodes 0).find? (fun n => f.src.kind n == "FnItem") | throw "function missing"
  let .ok none := (sourceStage f fn).check [] | throw "function treated as an implementation"

run_cmd do
  if let .error why := fixtures then throwError "{why}"

end Reference.ConstDispatchTests
