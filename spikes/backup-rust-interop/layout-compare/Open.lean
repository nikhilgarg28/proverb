import Proverb.CoreSpec.KernelLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
def words (s : String) : List String := (s.splitOn " ").filter (· != "")
def natE (a : KTm) (n : Nat) : KTm := eq (c "Nat") a (.nat n)
def main (args : List String) : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let P0 : Program := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let A ← match Proverb.ProofKernel.admitted P0.env P0.inductives P0.definitions P0.reserved with
    | .ok A => pure A
    | .error (d, e) => throw (IO.userError s!"{d}: {e}")
  let u (w : Nat) : Ty := .int w false false
  let start : Array Ty := #[.bool, .char, u 8, u 16, u 32, u 64, u 128, .ptr .bool, .static .str, .tuple [], .never]
  let mut pool := start
  let mut deep : Array Nat := start.map fun _ => 0
  let mut P := P0
  let mut (n, bad, pools, slowest) := (0, 0, 0, 0)
  let most := args.head!.toNat!
  for line in (← IO.FS.readFile "/private/tmp/claude-502/s/925039670424/scratchpad/ord/cases.txt").splitOn "\n" do
    if line == "" then continue
    if line == "-" then
      pool := start; deep := start.map (fun _ => 0); P := P0; pools := pools + 1
      if pools == most then break else continue
    let [what, want, _] := line.splitOn "\t" | throw (IO.userError line)
    let kind :: groups := what.splitOn ";" | throw (IO.userError line)
    let p := pool
    let inside := (groups.flatMap words).foldl (fun d i => max d deep[i.toNat!]!) 0
    let groups := groups.map fun g => (words g).map fun i => p[i.toNat!]!
    let least := (words kind)[1]!.toNat!
    let name := s!"T{pools}x{pool.size}"
    let k := (words kind)[0]!
    if k == "e" then
      P := { P with enums := P.enums ++ [{ name, plain := true, variants := groups.zipIdx.map fun (ts, i) => (s!"V{i}", ts) }] }
    else
      let fields := groups.head!.zipIdx.map fun (t, i) => (s!"f{i}", t)
      let align : Option Len := if least == 1 then none else some (.lit least)
      let d : StructDecl := { name := name, plain := true, fixedLayout := (k == "c"), align := align, fields := fields }
      P := { P with structs := P.structs ++ [d] }
    let T : Ty := .named name [] [] []
    pool := pool.push T
    let here := inside + (if k == "e" then 3 else 1)
    deep := deep.push here
    if here > 3 then continue
    n := n + 1
    let ws := (words want).map String.toNat!
    let l := layoutTerm P T
    let max : KTm := .nat P.maxSize
    let of (f : String) := apps (c f) [max, l]
    let s := of "Layout.spare"
    let facts : List (KTm × KTm) :=
      let nat := c "Nat"
      let snd (A B x : KTm) := apps (c "PSigma.snd" [1, 0]) [A, B, x]
      let _ := snd
      [(of "Layout.size", .nat ws[0]!), (of "Layout.align", .nat ws[1]!)]
    let pair : KTm → KTm → KTm := fun a b => apps (c "Layout.niche") [.nat 0, a, b, c "Bool.false"]
    let _ := pair
    let begin ← IO.monoMsNow
    let mut ok := true
    for (a, b) in facts do
      let goal := eq (c "Nat") a b
      match (do A.check (← lower {} [] [] [] (refl (c "Nat") b)) (← lower {} [] [] [] goal) : Except String Unit) with
      | .ok _ => pure ()
      | .error e => ok := false; if bad < 5 then IO.println s!"{line}: {e}"
    -- the spare values, with a count of 0 standing for none at all
    let want' := apps (c "Layout.niche") [.nat ws[3]!, .nat ws[4]!, .nat ws[6]!, c (if ws[2]! == 1 then "Bool.true" else "Bool.false")]
    if ws[6]! > 0 then
      match (do A.check (← lower {} [] [] [] (apps (c "Eq.refl" [1]) [c "Layout.Spare", want'])) (← lower {} [] [] [] (eq (c "Layout.Spare") s want')) : Except String Unit) with
      | .ok _ => pure ()
      | .error e => ok := false; if bad < 5 then IO.println s!"{line}: spare {e}"
    let model := Storage.layoutOf P T
    if (model.toOption.map fun l => (l.size, l.align, l.spare.map (·.count))) != some (ws[0]!, ws[1]!, if ws[6]! == 0 then none else some ws[6]!) then
      ok := false; if bad < 5 then IO.println s!"{line}: model {(model.toOption.map (·.size))}"
    let took := (← IO.monoMsNow) - begin
    if took > slowest then slowest := took; IO.println s!"{n}: {took} ms: {line}"; (← IO.getStdout).flush
    if !ok then bad := bad + 1
    if n % 50 == 0 then IO.println s!"{n} so far, {bad} differ"; (← IO.getStdout).flush
  IO.println s!"{n} types, {bad} differ"
