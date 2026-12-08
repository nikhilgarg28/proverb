/-
Random core programs, some correct and some with a planted mistake.

The property tested is the first clause of soundness (core.sound.statement):
a program the checker accepts never reaches a stuck state. This is testing,
not proof.
-/
import Proverb.GenericLitmus

namespace Proverb.Fuzz
open Proverb Proverb.Litmus

inductive PState where
  | uninit
  | pointsTo
  deriving BEq, Inhabited

structure Gen where
  seed : Nat
  next : Nat := 0
  tickets : List String := []
  /-- pointer local, permission variable, state -/
  ptrs : List (String × String × PState) := []
  /-- names that were live once: a ticket, or a pointer with a permission -/
  deadTickets : List String := []
  deadPtrs : List (String × String × PState) := []
  /-- locals holding a number the checker knows nothing about -/
  ints : List String := []
  /-- a lent local, its reference and its token, and the hold that lends it -/
  lends : List (String × String × String × String) := []
  deadLends : List (String × String × String × String) := []
  /-- a local held by `&mut`, and the hold's name -/
  holds : List (String × String) := []
  /-- array locals of three elements -/
  arrays : List String := []
  out : List Stmt := []
  deriving Inhabited

/-- A number that is lent or held is not ended or held again. -/
def Gen.busy (g : Gen) (x : String) : Bool :=
  g.lends.any (·.1 == x) || g.holds.any (·.1 == x)

def Gen.rand (g : Gen) (n : Nat) : Nat × Gen :=
  let s := (g.seed * 1103515245 + 12345) % 2147483648
  ((s / 65536) % (max n 1), { g with seed := s })

def Gen.name (g : Gen) (pre : String) : String × Gen :=
  (s!"{pre}{g.next}", { g with next := g.next + 1 })

def Gen.emit (g : Gen) (ss : List Stmt) : Gen := { g with out := g.out ++ ss }

def pick {α : Type} [Inhabited α] (xs : List α) (i : Nat) : α := xs.getD (i % (max xs.length 1)) default

/-- One action. With probability 1 in `slip` it is aimed at a name that is
no longer live, which plants a use after move, a use after free or a double
free. -/
def Gen.act (g : Gen) (slip : Nat) : Gen :=
  let (kind, g) := g.rand 7
  let (bad, g) := g.rand slip
  let (i, g) := g.rand 1000
  let (r, g) := g.name "r"
  match kind with
  | 0 =>
      let (t, g) := g.name "t"
      { g.emit [letv t Ticket (call "mint" [])] with tickets := t :: g.tickets }
  | 1 =>
      let pool := if bad == 0 then g.deadTickets else g.tickets
      if pool.isEmpty then g else
      let t := pick pool i
      { g.emit [letv r .unit (call "redeem" [.val (mv t)])] with
        tickets := g.tickets.filter (· != t), deadTickets := t :: g.deadTickets }
  | 2 =>
      let (p, g) := g.name "p"
      let (u, g) := g.name "u"
      { g.emit [letv p ptrT (call "alloc" [] [] [u])] with ptrs := (p, u, .uninit) :: g.ptrs }
  | 3 =>
      let pool := (if bad == 0 then g.deadPtrs else g.ptrs).filter (·.2.2 == .uninit)
      if pool.isEmpty then g else
      let (p, u, _) := pick pool i
      let (k, g) := g.name "k"
      { g.emit [letv r .unit (call "init" [.val (cp p), .val (.nat 7)] [.own u] [k])] with
        ptrs := (p, k, .pointsTo) :: g.ptrs.filter (·.1 != p), deadPtrs := (p, u, .uninit) :: g.deadPtrs }
  | 4 =>
      let pool := (if bad == 0 then g.deadPtrs else g.ptrs).filter (·.2.2 == .pointsTo)
      if pool.isEmpty then g else
      let (p, k, _) := pick pool i
      g.emit [letv r u32 (call "read" [.val (cp p)] [.shr k])]
  | 5 =>
      let pool := (if bad == 0 then g.deadPtrs else g.ptrs).filter (·.2.2 == .pointsTo)
      if pool.isEmpty then g else
      let (p, k, _) := pick pool i
      let (u, g) := g.name "u"
      { g.emit [letv r u32 (call "take" [.val (cp p)] [.own k] [u])] with
        ptrs := (p, u, .uninit) :: g.ptrs.filter (·.1 != p), deadPtrs := (p, k, .pointsTo) :: g.deadPtrs }
  | _ =>
      let live := g.ptrs.filter (·.2.2 == .uninit)
      if bad == 1 && live.length ≥ 2 then
        -- the slip: free one block with the permission for another
        let (p, _, _) := pick live i
        let (q, uq, _) := pick (live.filter (·.1 != p)) i
        { g.emit [letv r .unit (call "free" [.val (cp p)] [.own uq])] with
          ptrs := g.ptrs.filter (·.1 != q), deadPtrs := (q, uq, .uninit) :: g.deadPtrs }
      else
      let pool := (if bad == 0 then g.deadPtrs else g.ptrs).filter (·.2.2 == .uninit)
      if pool.isEmpty then g else
      let (p, u, _) := pick pool i
      { g.emit [letv r .unit (call "free" [.val (cp p)] [.own u])] with
        ptrs := g.ptrs.filter (·.1 != p), deadPtrs := (p, u, .uninit) :: g.deadPtrs }

def Gen.acts (g : Gen) (slip : Nat) : Nat → Gen
  | 0 => g
  | n + 1 => (g.act slip).acts slip n

/-- A short run of actions, returned as statements. -/
def Gen.sub (g : Gen) (slip n : Nat) : List Stmt × Gen :=
  let g' := ({ g with out := [] }).acts slip n
  (g'.out, { g' with out := g.out })

/-- An action, or one of three compound forms: a branch, a loop that runs
once, and a pointer packed into a struct with its permission and taken out
again. -/
def Gen.step (g : Gen) (slip : Nat) : Gen :=
  let (kind, g) := g.rand 19
  let (bad, g) := g.rand slip
  let (i, g) := g.rand 1000
  match kind with
  | 10 | 11 =>
      let (x, g) := g.name "x"
      { g.emit [letv x u32 (call "opaque" [.val (.nat (i % 3))])] with ints := x :: g.ints }
  | 12 | 13 =>
      if g.ints.isEmpty then g else
      let x := pick g.ints i
      let (c, g) := g.name "c"
      let (d, g) := g.name "d"
      -- the slip: the test is about another number, or there is no test
      let others := g.ints.filter (· != x)
      let tested := if bad == 0 && !others.isEmpty then pick others (i / 7) else x
      let test := letv c .bool (.prim "lt" (.nat 0) (cp tested))
      let divide := letv d u32 (.prim "div" (.nat 100) (cp x))
      if bad == 1 then g.emit [divide]
      else if i % 2 == 0 then g.emit [test, ite (cp c) (blk [divide, .end_ d]) .skip]
      else g.emit [test, assertS (cp c), divide]
  | 14 =>
      let free := g.ints.filter fun x => !(g.busy x)
      if free.isEmpty then g else
      let x := pick free i
      let (r, g) := g.name "ref"
      let (a, g) := g.name "alive"
      let (e, g) := g.name "lent"
      { g.emit (usingShr "u32" e r x a) with lends := (x, r, a, e) :: g.lends }
  | 15 | 16 =>
      -- the slip: a reference whose lifetime has ended
      let pool := if bad == 0 then g.deadLends else g.lends
      if pool.isEmpty then g else
      let (_, r, a, _) := pick pool i
      let (v, g) := g.name "v"
      -- directly, or by a function that takes the reference and the token
      if i % 2 == 0 then g.emit (readRef "u32" v r a)
      else g.emit [letv v u32 (call "get" [.val (cp r)] [.shr a])]
  | 17 =>
      if g.lends.isEmpty then g else
      let (x, r, a, e) := pick g.lends i
      { g.emit (endShr "u32" e a) with
        lends := g.lends.filter (·.1 != x), deadLends := (x, r, a, e) :: g.deadLends }
  | 18 =>
      -- a number goes out of scope; the slip is to do it while the number is lent or held
      let lentNow := g.ints.filter fun x => g.busy x
      let free := g.ints.filter fun x => !(g.busy x)
      let pool := if bad == 0 then lentNow else free
      if pool.isEmpty then g else
      let x := pick pool i
      { g.emit [.end_ x] with ints := g.ints.filter (· != x) }
  | 7 =>
      let (body, g) := g.sub slip (i % 3 + 1)
      -- the slip: one branch does the work and the other does nothing
      g.emit [ite (.bool (i % 2 == 0)) (blk body) (if bad == 0 then .skip else blk body)]
  | 8 =>
      let (l, g) := g.name "L"
      let (body, g) := g.sub slip (i % 3 + 1)
      g.emit [.loop l (blk (body ++ [.brk l]))]
  | 9 =>
      let pool := g.ptrs.filter (·.2.2 == .pointsTo)
      if pool.isEmpty then g else
      let (p, k, _) := pick pool i
      -- the slip: store the permission of another pointer
      let others := pool.filter (·.1 != p)
      let kUsed := if bad == 0 && !others.isEmpty then (pick others i).2.1 else k
      let (b, g) := g.name "b"
      let (p2, g) := g.name "p"
      let (k2, g) := g.name "k"
      { g.emit [
          .var b Box,
          .assign (.field b "p") (.use (mv p)),
          .assign (.field b "val") (.use (.nat 7)),
          .put (.field b "own") kUsed,
          .pack b,
          .unpack b,
          .take k2 (.field b "own"),
          letv p2 ptrT (.use (.move (.field b "p")))] with
        ptrs := (p2, k2, .pointsTo) :: g.ptrs.filter (·.1 != p) }
  | _ => g.act slip

/-- Holds and elements. -/
def Gen.more (g : Gen) (slip : Nat) : Gen :=
  let (kind, g) := g.rand 5
  let (bad, g) := g.rand slip
  let (i, g) := g.rand 1000
  match kind with
  | 0 =>
      -- a number held by &mut; the slip is to use it directly while it is held
      let free := g.ints.filter fun x => !(g.busy x)
      if free.isEmpty then g else
      let x := pick free i
      let (h, g) := g.name "held"
      let (u, g) := g.name "u"
      let target := if bad == 0 then Place.loc x else .loc h
      { g.emit [.hold h .mut (.loc x), letv u .unit (call "bump" [.mut target]), .end_ u] with holds := (x, h) :: g.holds }
  | 1 =>
      if g.holds.isEmpty then g else
      let (x, h) := pick g.holds i
      { g.emit [.release h] with holds := g.holds.filter (·.1 != x) }
  | 2 =>
      let (a, g) := g.name "arr"
      { g.emit [letv a (.array u32 2) (.array [.nat 1, .nat 2])] with arrays := a :: g.arrays }
  | 3 =>
      -- an element read at a number the checker knows nothing about (0, 1 or
      -- 2); the slip is to read it with no test
      if g.arrays.isEmpty || g.ints.isEmpty then g else
      let a := pick g.arrays i
      let x := pick g.ints (i / 3)
      let (c, g) := g.name "c"
      let (v, g) := g.name "v"
      let read := letv v u32 (.use (.copy (el a (.loc x))))
      if bad == 0 then g.emit [read]
      else g.emit [letv c .bool (.prim "lt" (cp x) (.nat 2)), ite (cp c) (blk [read, .end_ v]) .skip, .end_ c]
  | _ =>
      -- two elements exchanged; the slip is to pass one element twice
      if g.arrays.isEmpty || g.ints.isEmpty then g else
      let a := pick g.arrays i
      let x := pick g.ints (i / 3)
      let (c, g) := g.name "c"
      let (u, g) := g.name "u"
      if bad == 0 then
        g.emit [letv c .bool (.prim "lt" (cp x) (.nat 2)),
          ite (cp c) (blk [letv u .unit (call "swap" [.mut (el a (.loc x)), .mut (el a (.loc x))]), .end_ u]) .skip,
          .end_ c]
      else g.emit [letv u .unit (call "swap" [.mut (el a (.lit 0)), .mut (el a (.lit 1))]), .end_ u]

def Gen.steps (g : Gen) (slip : Nat) : Nat → Gen
  | 0 => g
  | n + 1 =>
      let (k, g') := g.rand 4
      (if k == 0 then g'.more slip else g'.step slip).steps slip n

/-- Release everything still live. With probability 1 in `slip` one thing is
skipped, which plants a leak. -/
def Gen.cleanup (g : Gen) (slip : Nat) : Gen :=
  let (skip, g) := g.rand slip
  let g := g.holds.foldl (fun g (_, h) => g.emit [.release h]) g
  let g := g.lends.foldl (fun g (_, _, a, e) => g.emit (endShr "u32" e a)) g
  let tickets := if skip == 0 then g.tickets.drop 1 else g.tickets
  let g := tickets.foldl (fun g t =>
    let (r, g) := g.name "r"
    g.emit [letv r .unit (call "redeem" [.val (mv t)])]) g
  g.ptrs.foldl (fun g (p, k, st) =>
    let (r, g) := g.name "r"
    let (u, g) := g.name "u"
    match st with
    | .uninit => g.emit [letv r .unit (call "free" [.val (cp p)] [.own k])]
    | .pointsTo => g.emit [
        letv r u32 (call "take" [.val (cp p)] [.own k] [u]),
        letv (r ++ "f") .unit (call "free" [.val (cp p)] [.own u])]) g

/-- Primitive names, operand types and boundary literals are independent:
the checker must reject combinations the interpreter cannot execute. -/
def genPrimitive (seed : Nat) : Program :=
  let g : Gen := { seed := seed * 7919 + 17 }
  let (op, g) := g.rand 14
  let (kind, g) := g.rand 3
  let (x, g) := g.rand 10
  let (y, _) := g.rand 10
  let name := pick ["add", "sub", "mul", "div", "eq", "lt", "ne", "mystery", "mod", "shl32", "shr32", "band", "bor", "bxor"] op
  let numbers := [0, 1, 31, 32, 33, 65535, 65536, 2147483648, 4294967295, 4294967296]
  let a := if kind == 0 then Operand.bool (x % 2 == 0) else .nat (pick numbers x)
  let b := if kind == 0 then Operand.bool (y % 2 == 0) else if kind == 1 then .nat (pick numbers y) else .bool true
  let t := if name == "eq" || name == "lt" || name == "ne" || kind == 0 then Ty.bool else u32
  prog t [letv "value" t (.prim name a b), .ret (cp "value") []]

def genWidePrimitive (seed : Nat) : Program :=
  let g : Gen := { seed := seed * 7919 + 31 }
  let (w,g) := g.rand 5
  let bits := pick [8,16,32,64,128] w
  let (sg,g) := g.rand 2
  let signed := sg == 1
  let low : Int := if signed then -(2 ^ (bits-1)) else 0
  let high : Int := (if signed then 2 ^ (bits-1) else 2 ^ bits) - 1
  let (o,g) := g.rand 10
  let op := pick ["add","sub","mul","div","mod","shl","shr","band","bor","bxor"] o
  let (a,g) := g.rand 7
  let (b,g) := g.rand 7
  let (bad,_) := g.rand 5
  let nums := [low,low+1,-1,0,1,high,high+1]
  let x := Operand.integer bits signed (pick nums a)
  let shift := op == "shl" || op == "shr"
  let y := if shift && bad != 0 then Operand.nat (pick [0,bits-1,bits,bits+1,4294967295,1,2] b)
    else Operand.integer bits signed (pick nums b)
  let ty := if signed then Ty.sint bits else .int bits
  let name := op ++ "_" ++ (if signed then "i" else "u") ++ toString bits
  prog (if bad == 1 then .bool else ty) [letv "r" (if bad == 1 then .bool else ty) (.prim name x y), .ret (cp "r") []]

def genProgram (seed : Nat) : Program :=
  if seed % 211 == 0 then
    let test := pick [GenericLitmus.GenericTokenCallCase.create, .forward, .missingResource,
      .incorrectProof, .wrongArity, .untypedCall, .cycle] (seed / 211)
    GenericLitmus.genericTokenCallProgram test
  else
  if seed % 199 == 0 then
    let test := pick [GenericLitmus.TokenResultCase.create, .validate, .wrongLocation, .separateLocations,
      .wrongProof, .missingProof, .reusedName, .malformedDomain, .untypedReturn] (seed / 199)
    GenericLitmus.tokenResultProgram test
  else
  if seed % 197 == 0 then
    let test := pick [GenericLitmus.TokenCallCase.forward,.borrow,.borrowedAlias,.wrongLocation,
      .wrongContribution,.wrongArgument,.useAfterMove,.duplicateInput,.duplicateReturn,.borrowedReturn,
      .borrowedSplit,.bypass,.cycle,.bodyless,.address,.wrongReturn,.dependent,.wrongProof,.sharedThenOwned] (seed / 197)
    GenericLitmus.tokenCallProgram test
  else
  if seed % 191 == 0 then
    let tests := GenericLitmus.tokenFlowCases
    (tests[seed / 191 % tests.length]?.map Test.prog).getD (genPrimitive seed)
  else
  if seed % 179 == 0 then
    let test := pick [GenericLitmus.TokenPairCase.update, .noFrame, .wrongOld, .wrongNew, .stale, .wrongCarrier,
      .pair, .alias, .equalContributions, .differentLocations, .wrongProof, .wrongConclusion, .preservesLocation] (seed / 179)
    GenericLitmus.tokenPairProgram test
  else
  if seed % 163 == 0 then
    let test := pick [GenericLitmus.TokenStepCase.accept, .missing, .duplicateLocation, .duplicateToken,
      .unrelatedProof, .wrongCarrier, .roundTrip, .differentLocations, .alias, .consumed, .wrongSplit] (seed / 163)
    GenericLitmus.tokenStepProgram test
  else
  if seed % 127 == 0 then
    let g : Gen := { seed := seed * 7919 + 17 }
    let (count,g) := g.rand 6
    let (choice,g) := g.rand (count + 2)
    let (unrelated,_) := g.rand 5
    GenericLitmus.createInput (count + 2) (.bound (choice + 1)) (unrelated != 0)
  else
  if seed % 7 == 0 then genWidePrimitive seed else
  if seed % 23 == 0 then
    let w := [32,64,16].getD ((seed / 23) % 3) 32
    let signed := (seed / 69) % 2 == 0
    let delta := Int.ofNat ((seed / 138) % 5) - 2
    let n := (if signed then -(Int.ofNat (2^(w-1))) else Int.ofNat (2^w-1)) + delta
    let correct := (seed / 690) % 2 == 0
    let ret := if correct then Ty.targetInt w signed else if signed then .sint w else .int w
    prog ret [.ret (.targetInteger w signed n) []]
  else
  if seed % 17 == 0 then
    let w := [8,16,32,64,128].getD ((seed / 17) % 5) 8
    let signed := (seed / 68) % 2 == 0
    let delta := Int.ofNat ((seed / 136) % 5) - 2
    let n := (if signed then -(Int.ofNat (2^(w-1))) else Int.ofNat (2^w-1)) + delta
    prog (if signed then .sint w else .int w) [.ret (.integer w signed n) []]
  else
  if seed % 19 == 0 then pick (decisionTests.map (·.prog)) (seed / 19) else
  if seed % 13 == 0 then pick (foreignTests.map (·.prog)) (seed / 13) else
  if seed % 11 == 0 then genPrimitive seed else
  let g : Gen := { seed := seed * 7919 + 17 }
  let (n, g) := g.rand 14
  let g := (g.steps 9 (n + 2)).cleanup 6
  withCore .unit (g.out ++ [retU])

structure Tally where
  accepted : Nat := 0
  rejected : Nat := 0
  /-- accepted and then stuck: a counterexample to soundness -/
  unsound : List Nat := []
  /-- rejected, and stuck when run anyway: undefined behaviour the checker prevented -/
  caught : Nat := 0
  deriving Inhabited

def fuzz (count : Nat) (env : Lean.Environment) : Tally := Id.run do
  let mut t : Tally := {}
  for seed in [0:count] do
    let p := genProgram seed
    let stuck := (runMain p).isStuck
    match checkProgram p (some env) with
    | .ok _ =>
        t := { t with accepted := t.accepted + 1 }
        if stuck then t := { t with unsound := seed :: t.unsound }
    | .error _ =>
        t := { t with rejected := t.rejected + 1 }
        if stuck then t := { t with caught := t.caught + 1 }
  return t

end Proverb.Fuzz
