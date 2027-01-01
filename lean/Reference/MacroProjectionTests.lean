/-! A complete record construction selects a receiver and an ordered
list of projections. Sources need not have the same ordinals as their
destinations. Core still checks all moves in the resulting method. -/
namespace Reference.MacroProjection

structure Entry where
  dst : Nat
  receiver : Nat
  src : Nat

def place (types : List Nat) (self : Nat) (xs : List Entry) :
    Option (List (Nat × Nat)) :=
  if (xs.map Entry.dst).mergeSort == List.range types.length &&
      xs.all fun e => e.receiver == self && e.src < types.length &&
        types[e.dst]? == types[e.src]? then
    some (xs.map (fun e => (e.dst, e.src)))
  else none

theorem keepsOrder {ts r xs ys} (h : place ts r xs = some ys) :
    ys = xs.map (fun e => (e.dst, e.src)) := by
  unfold place at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

#guard place [] 0 [] == some []
#guard place [3, 3] 7 [⟨1,7,0⟩,⟨0,7,1⟩] == some [(1,0),(0,1)]
#guard place [3, 4] 7 [⟨1,7,0⟩,⟨0,7,1⟩] == none
#guard place [3] 7 [⟨0,8,0⟩] == none
#guard place [3] 7 [⟨0,7,1⟩] == none
#guard place [3, 3] 7 [⟨0,7,1⟩,⟨0,7,0⟩] == none
#guard place [3] 7 [] == none

private def trials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let s := (1664525 * seed + 1013904223) % 4294967296
    let size := (s % 24) + 1
    let ts := List.replicate size 2
    let xs := (List.range size).reverse.map fun i => Entry.mk i s ((i+1)%size)
    (place ts s xs).isSome && (place ts s xs.tail).isNone &&
      (place ts (s+1) xs).isNone && (place ts s (xs ++ xs)).isNone && trials n s

#guard trials 96 11

/- An implementation quote contributes a header and a payload. When
all reachable constructors name one header, the collector can reserve it
without inspecting how control flows between the constructors. The guest
still chooses the payload. Core checks it against the actual subject. -/
def reserve : List Nat → Option Nat
  | [] => none
  | h :: hs => if hs.all (· == h) then some h else none

theorem reservedHeader {hs h selected} (ok : reserve hs = some h)
    (origin : selected ∈ hs) : selected = h := by
  cases hs with
  | nil => contradiction
  | cons a xs =>
    simp only [reserve] at ok
    split at ok
    · rename_i same
      cases ok
      rcases List.mem_cons.mp origin with rfl | later
      · rfl
      · exact of_decide_eq_true (by simpa using (List.all_eq_true.mp same selected later))
    · contradiction

#guard reserve [] == none
#guard reserve [11] == some 11
#guard reserve [11, 11] == some 11
#guard reserve [11, 12] == none

private def headers : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let h := (1664525 * seed + 1013904223) % 4294967296
    let xs := List.replicate (h % 13 + 1) h
    reserve xs == some h && (reserve (xs ++ [h+1])).isNone && headers n h
#guard headers 96 31

/- A declaration can be reserved by header, but the receiver and payload
   come from the evaluated result. Even a rejected payload has a site.
   An out-of-scope constructor cannot be interpreted as slot zero. -/
def selected (headers : List Nat) (slot : Nat) (types : List Nat)
    (receiver : Nat) (payload : List Entry) :
    Option (Nat × Option (List (Nat × Nat))) := do
  let promised ← reserve headers
  let declared ← headers[slot]?
  if declared != promised then none else some (slot, place types receiver payload)

theorem selectedSite {hs i ts r xs j ys}
    (ok : selected hs i ts r xs = some (j, ys)) :
    j = i ∧ ys = place ts r xs := by
  unfold selected at ok
  cases e : reserve hs <;> simp [e] at ok
  cases d : hs[i]? <;> simp [d] at ok
  exact ⟨ok.2.1.symm, ok.2.2.symm⟩

#guard selected [4, 4] 1 [7] 0 [] == some (1, none)
#guard selected [4, 4] 1 [7] 0 [⟨0,0,0⟩] == some (1, some [(0,0)])
#guard selected [4, 5] 1 [] 0 [] == none
#guard selected [4] 1 [] 0 [] == none

private def selectTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let s := (1664525 * seed + 1013904223) % 4294967296
    let len := s % 13 + 1
    let hs := List.replicate len n
    let k := s / 13 % len
    selected hs k [2] s [⟨0,s,0⟩] == some (k, some [(0,0)]) &&
      selected hs k [2] s [⟨0,s+1,0⟩] == some (k, none) &&
      (selected hs len [] s []).isNone && selectTrials n s
#guard selectTrials 96 13

/- The owner of a quote (a helper or the entry itself) and the entry
   invoking it may differ. Authorization belongs to the entry's resolved
   closure. Two owners can have the same local slot. -/
def lookup (owners : List Nat) (catalog : Nat → List Nat) (owner slot : Nat) :
    Option (Nat × Nat × Nat) := do
  if owner ∉ owners then return ← none
  let literal ← (catalog owner)[slot]?
  return (owner, slot, literal)

theorem authorized {owners catalog owner slot a b c}
    (ok : lookup owners catalog owner slot = some (a, b, c)) :
    a ∈ owners ∧ a = owner ∧ b = slot ∧ (catalog a)[b]? = some c := by
  by_cases h : owner ∈ owners
  · cases e : (catalog owner)[slot]? <;> simp [lookup, h, e] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact ⟨h, rfl, rfl, e⟩
  · simp [lookup, h] at ok

private def ownerTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let s := (1664525 * seed + 1013904223) % 4294967296
    let f := fun k => [k, k+1]
    let a := 2 + s % 16
    lookup [0,a] f a 0 == some (a,0,a) &&
      lookup [1,a] f a 1 == some (a,1,a+1) &&
      (lookup [0,a] f 1 0).isNone && (lookup [a] f a 2).isNone &&
      ownerTrials n s
#guard ownerTrials 96 73

/- A scalar operand is evaluated by the guest, then embedded only at
   a hole of the matching type. Shape and arity can determine the cache
   bucket without supplying the value of the operand. -/
inductive Carrier where
  | number (width : Nat) (signed : Bool)
  | truth
  | character
  deriving DecidableEq, Repr

structure Atom where
  carrier : Carrier
  value : Nat
  deriving DecidableEq, Repr

def embed (expected : Carrier) (result : Atom) : Option Atom :=
  if result.carrier = expected then some result else none

theorem embedded {c v a} (ok : embed c v = some a) :
    a = v ∧ a.carrier = c := by
  unfold embed at ok
  split at ok
  · cases ok
    exact ⟨rfl, by assumption⟩
  · contradiction

theorem sameObservation {f : Nat → Atom} {a b : Nat} (same : a = b) (c : Carrier) :
    embed c (f a) = embed c (f b) := by rw [same]

#guard embed .truth ⟨.truth,1⟩ == some ⟨.truth,1⟩
#guard (embed (.number 32 false) ⟨.number 64 false,1⟩).isNone
#guard (embed .truth ⟨.character,1⟩).isNone
private def atomTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let h := (1664525 * seed + 1013904223) % 4294967296
    let f := fun size => Atom.mk (.number 64 false) (size * 2 + 7)
    let a := f (h % 24)
    embed a.carrier a == some a &&
      (embed (.number 64 true) a).isNone &&
      (embed .truth a).isNone && atomTrials n h
#guard atomTrials 96 91

/- A prepared prelude contains exactly the result of checking the fixed
   prefix, in a particular store lineage. No client judgment is retained.
   This models the reuse boundary, independently of Core's checking rules. -/
structure Prefix where
  layers : List Nat
  declarations : List Nat
  deriving DecidableEq

def resume {α β : Type} (admit : Prefix → Option α)
    (base current : Prefix) (saved : α) (guest : α → Option β) : Option β :=
  if base = current then guest saved else (admit current).bind guest

theorem checkAfter {α β : Type} {admit : Prefix → Option α}
    {base : Prefix} {saved : α} (checked : admit base = some saved)
    (current : Prefix) (guest : α → Option β) :
    resume admit base current saved guest = (admit current).bind guest := by
  by_cases h : base = current
  · subst current
    simp [resume, checked]
  · simp [resume, h]

private def prefixTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let v := (1664525 * seed + 1013904223) % 4294967296
    let base : Prefix := ⟨[v], [1]⟩
    let admit := fun (p : Prefix) =>
      if p.declarations == [1] then p.layers.head? else none
    resume admit base base v (fun _ => (none : Option Nat)) == none &&
    resume admit base base v some == some v &&
    resume admit base ⟨[v+1],[1]⟩ v some == some (v+1) &&
    resume admit base ⟨[v],[2]⟩ v some == none && prefixTrials n v
#guard prefixTrials 96 55

/- A producer can share its invocation with a second declaration
   exactly to the extent that their observable inputs agree. A call
   contributes its callee's reads, including those in either branch. -/
structure Subject where
  fields : Nat
  name : String

def input (readsName : Bool) (s : Subject) : Nat × Option String :=
  (s.fields, if readsName then some s.name else none)

inductive Observe where
  | name
  | count
  | call (body : Observe)
  | concat (a b : Observe)
  | choose (test yes no : Observe)

def Observe.names : Observe → Bool
  | .name => true
  | .count => false
  | .call f => f.names
  | .concat a b => a.names || b.names
  | .choose c a b => c.names || a.names || b.names

def Observe.run (s : Subject) : Observe → String
  | .name => s.name
  | .count => toString s.fields
  | .call f => f.run s
  | .concat a b => a.run s ++ b.run s
  | .choose c a b => if c.run s = "Ping" then a.run s else b.run s

private theorem Observe.equal {s t : Subject} (fields : s.fields = t.fields)
    (f : Observe) (names : f.names = true → s.name = t.name) : f.run s = f.run t := by
  induction f with
  | name => exact names rfl
  | count => simp [run, fields]
  | call _ ih => exact ih names
  | concat a b ia ib =>
    simp only [run, ia (fun h => names (by simp [Observe.names,h])),
      ib (fun h => names (by simp [Observe.names,h]))]
  | choose c a b ic ia ib =>
    simp only [run, ic (fun h => names (by simp [Observe.names,h])),
      ia (fun h => names (by simp [Observe.names,h])),
      ib (fun h => names (by simp [Observe.names,h]))]

theorem sameInput {s t : Subject} {f : Observe}
    (h : input f.names s = input f.names t) : f.run s = f.run t := by
  have pair := Prod.mk.inj h
  apply Observe.equal pair.1
  intro reads
  simpa [reads] using pair.2

private def nameTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1664525 * seed + 1013904223) % 4294967296
    let a : Subject := ⟨k % 24, "Ping"⟩
    let b : Subject := ⟨k % 24, "Pong"⟩
    let f := Observe.choose (.call (.call .name)) .count (.concat .count .count)
    input false a == input false b && input f.names a != input f.names b &&
    f.run a != f.run b && nameTrials n k
#guard nameTrials 96 19

/- A name crossing an expression hole has the ordinary literal type.
   An identifier hole has a separate contract. The compiler debits the
   scalar count before copying a string into a composed expression. -/
inductive HoleType where
  | text
  | boolean
  | number
  | identifier
  deriving DecidableEq

def placeText (atType : HoleType) (room : Nat) (name : String) : Option (String × Nat) :=
  if atType = .text ∧ name.length ≤ room then some (name, room - name.length)
  else none

theorem placeTextExact {hole fuel name value left}
    (h : placeText hole fuel name = some (value, left)) :
    hole = .text ∧ value = name ∧ value.length + left = fuel := by
  unfold placeText at h
  split at h
  · rename_i ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨ok.1, rfl, Nat.add_sub_of_le ok.2⟩
  · contradiction

theorem composeText (a b : String) (room : Nat) :
    placeText .text room (a ++ b) =
    (placeText .text room a).bind fun x =>
      (placeText .text x.2 b).map fun y => (x.1 ++ y.1, y.2) := by
  by_cases ha : a.length ≤ room
  · by_cases hb : b.length ≤ room - a.length
    · have hab : a.length + b.length ≤ room := by omega
      simp [placeText, ha, hb, hab, Nat.sub_sub]
    · have hab : ¬ (a.length + b.length ≤ room) := by omega
      simp [placeText, ha, hb, hab]
  · have hab : ¬ (a.length + b.length ≤ room) := by omega
    simp [placeText, ha, hab]

private def textTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let str := "é?#" ++ toString k
    placeText .text str.length str == some (str, 0) &&
    placeText .text (str.length - 1) str == none &&
    placeText .identifier (str.length + 1) str == none &&
    placeText .boolean str.length str == none &&
    placeText .number str.length str == none && textTrials n k
#guard textTrials 96 117
#guard placeText .text 0 "" == some ("", 0)
/- An unavailable guest operation remains unavailable on every path.
   A more precise error may refer to a member within that operation.
   It must not use a different source file or an unrelated expression. -/
structure Origin where
  file : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq, BEq

def Origin.covers (outer inner : Origin) : Prop :=
  outer.file = inner.file ∧ outer.start ≤ inner.start ∧ inner.stop ≤ outer.stop

instance (outer inner : Origin) : Decidable (outer.covers inner) := by
  unfold Origin.covers
  infer_instance

def explain (atOp : Origin) (members : List Origin) : Origin :=
  (members.find? (fun member => decide (atOp.covers member))).getD atOp

theorem explainedWithin (atOp : Origin) (members : List Origin) :
    atOp.covers (explain atOp members) := by
  induction members with
  | nil => simp [explain, Origin.covers]
  | cons hd tl ih =>
    by_cases h : atOp.covers hd
    · simp [explain, List.find?, h]
    · simpa [explain, List.find?, h] using ih

private def originTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let outer : Origin := ⟨k,k+1,k+12⟩
    let part : Origin := ⟨k,k+3,k+10⟩
    let other := [{part with file := k+1}, {part with start := k}, {part with stop := k+13}]
    explain outer other == outer && explain outer (other ++ [part,outer]) == part &&
    originTrials n k
#guard originTrials 96 177

/- A method header admits several possible expression templates. The
   guest selects one site with its own ordered operand vector. Site
   identity includes the lexical owner. Declaration inputs occupy a
   private prefix of the graph and are never expression operands. -/
structure MethodQuote where
  owner : Nat
  site : Nat
  slots : List Nat
  deriving BEq

def applyMethod (allowed : List (Nat × Nat)) (base : Nat) (graph : List Nat)
    (q : MethodQuote) (operands : List Nat) : Option ((Nat × Nat) × List Nat) :=
  if allowed.contains (q.owner, q.site) &&
      operands.all (fun i => base ≤ i) &&
      operands.map (fun i => graph[i - base]?) == q.slots.map some
  then some ((q.owner, q.site), operands)
  else none

theorem selectedBody {allowed base graph q xs selected} :
    applyMethod allowed base graph q xs = some selected →
    selected = ((q.owner, q.site), xs) := by
  unfold applyMethod
  split
  · exact fun h => (Option.some.inj h).symm
  · simp

private def methodTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let b := k % 30 + 1
    let q : MethodQuote := ⟨k, 3, [1,1]⟩
    let allowed := [(k,0), (k,3)]
    let go := applyMethod allowed b [1,1,2]
    go q [b+1,b] == some ((k,3),[b+1,b]) &&
    go q [b,b+1] == some ((k,3),[b,b+1]) &&
    go q [b,b] == some ((k,3),[b,b]) &&
    go {q with site := 0, slots := []} [] == some ((k,0),[]) &&
    go {q with owner := k+1} [b,b] == none &&
    go q [b-1,b] == none && go q [b,b+2] == none &&
    go q [b,b+3] == none && go q [b] == none && go q [b,b,b] == none &&
    methodTrials n k
#guard methodTrials 128 311

/- Both tiers can quote ordinary expressions. Only expression
   templates may contain resolved user-macro calls. The restriction
   follows the selected declaration's dependencies before evaluation. -/
def permittedQuote (declaring userCall : Bool) : Bool :=
  !(declaring && userCall)

theorem declaringClosure (calls : List Bool)
    (accepted : calls.all (permittedQuote true) = true) :
    true ∉ calls := by
  intro h
  have bad := List.all_eq_true.mp accepted true h
  simp [permittedQuote] at bad

#guard permittedQuote false true && permittedQuote true false
#guard !([false,true,false].all (permittedQuote true))

/- An unused type parameter cannot affect a closed typed expression.
   Its private argument is still consumed by the constructor. Erase
   the entire prefix only if there are no type-parameter references. -/
def splitArguments (captures : Nat) (dependent : Bool) (args : List Nat) :
    Option (List Nat × List Nat) :=
  if captures ≤ args.length then
    some (if dependent then args.take captures else [], args.drop captures)
  else none

theorem closedOperands (xs ys body : List Nat) (size : xs.length = ys.length) :
    splitArguments xs.length false (xs ++ body) =
    splitArguments xs.length false (ys ++ body) := by
  simp [splitArguments, size]

private def captureTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let tail := [k+3,k+2,k+3]
    let args := k :: (k+1) :: tail
    splitArguments 2 false args == some ([],tail) &&
    splitArguments 2 true args == some ([k,k+1],tail) &&
    splitArguments 0 false args == some ([],args) &&
    splitArguments 6 false args == none &&
    captureTrials n k
#guard captureTrials 128 277
/- Canonical result types are interned in the enclosing program.
   Two methods returning a tuple of values and a tuple of places can
   have the same type id. Their result conventions must also agree. -/
structure ResultHeader where
  typeId : Nat
  mode : Nat
  components : List Nat
  deriving DecidableEq

def agrees (a b : ResultHeader) : Bool :=
  decide (a.typeId = b.typeId) && decide (a.mode = b.mode) &&
  decide (a.components = b.components)

theorem commonResult (h : ResultHeader) (hs : List ResultHeader)
    (ok : hs.all (agrees h) = true) (chosen : ResultHeader)
    (member : chosen ∈ hs) : chosen = h := by
  have same := List.all_eq_true.mp ok chosen member
  cases chosen
  cases h
  simp [agrees] at same
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
  rfl

private def resultTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let h : ResultHeader := ⟨k, 1, [1,2]⟩
    [h,h].all (agrees h) &&
    !agrees h {h with typeId := k+1} &&
    !agrees h {h with mode := 2} &&
    !agrees h {h with components := [2,1]} &&
    !agrees h {h with components := []} &&
    resultTrials n k
#guard resultTrials 128 701
/- Each yielded place is checked with the corresponding component
   of the selected method's result, in the scope of the producer. -/
inductive PlaceKind where
  | value | immutable | writable
  deriving DecidableEq
open PlaceKind

def yieldsPlace (mutableResult : Bool) (p : PlaceKind) : Bool :=
  match p with
  | .value => false
  | .immutable => !mutableResult
  | .writable => true

def yieldsAll : List Bool → List PlaceKind → Bool
  | [], [] => true
  | m :: ms, p :: ps => yieldsPlace m p && yieldsAll ms ps
  | _, _ => false

theorem mutableNeedsWritable (prior : List Bool) (xs : List PlaceKind)
    (modes : List Bool) (p : PlaceKind) (ps : List PlaceKind)
    (len : prior.length = xs.length)
    (ok : yieldsAll (prior ++ true :: modes) (xs ++ p :: ps) = true) :
    p = writable := by
  induction prior generalizing xs with
  | nil =>
    cases xs with
    | nil => cases p <;> simp_all [yieldsAll, yieldsPlace]
    | cons => simp at len
  | cons m ms ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.cons_append, yieldsAll, Bool.and_eq_true] at ok
      exact ih xs len ok.2

private def yieldTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let count := k % 11
    let ms := List.replicate count false ++ [true,false]
    let xs := List.replicate count immutable
    yieldsAll ms (xs ++ [writable,immutable]) &&
    !yieldsAll ms (xs ++ [immutable,writable]) &&
    !yieldsAll ms (xs ++ [value,immutable]) &&
    !yieldsAll ms (xs ++ [writable]) &&
    yieldTrials n k
#guard yieldTrials 128 11
/- Discover the extra scalar primitives from resolved calls in the
   private program. The implementation keys the set by function identity.
   A method that occurs only in generated code creates no dependency. -/
structure MethodCall where
  ident : Nat
  guest : Bool
  primitive : Bool
  array : Bool

def needsScalar (c : MethodCall) : Bool :=
  c.guest && c.primitive && !c.array

def scalarDependencies (calls : List MethodCall) : List Nat :=
  (calls.filter needsScalar).map MethodCall.ident

theorem scalarDependencyOrigin (i : Nat) (calls : List MethodCall)
    (member : i ∈ scalarDependencies calls) :
    ∃ c ∈ calls, c.ident = i ∧ c.guest = true ∧ c.primitive = true ∧ c.array = false := by
  obtain ⟨c, ok, rfl⟩ := List.mem_map.mp member
  obtain ⟨contains, needed⟩ := List.mem_filter.mp ok
  simp [needsScalar] at needed
  exact ⟨c, contains, rfl, needed.1.1, needed.1.2, needed.2⟩

private def methodCallTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let c : MethodCall := ⟨k,true,true,false⟩
    scalarDependencies [c, {c with ident := k+1, array := true},
      {c with ident := k+2, guest := false}, {c with ident := k+3, primitive := false},
      {c with ident := k+4}] == [k,k+4] &&
    methodCallTrials n k
#guard methodCallTrials 128 41
/- Checking a primitive's contract requires logical definitions too.
   Only library logic calls qualify, recursively. The private evaluator
   obtains no additional executable functions through this closure. -/
inductive ContractRead (roots : List Nat) (refs : Nat → List Nat)
    (libraryLogic : Nat → Bool) : Nat → Prop where
  | root {i} : i ∈ roots → ContractRead roots refs libraryLogic i
  | read {i j} : ContractRead roots refs libraryLogic i →
    j ∈ refs i → libraryLogic j = true → ContractRead roots refs libraryLogic j

theorem noExtraExecutable (roots : List Nat) (refs : Nat → List Nat)
    (libraryLogic : Nat → Bool) (i : Nat)
    (reachable : ContractRead roots refs libraryLogic i)
    (runtime : libraryLogic i = false) : i ∈ roots := by
  cases reachable with
  | root h => exact h
  | read _ _ allowed => simp [runtime] at allowed

private def freshReads (seen : List Nat) (libraryLogic : Nat → Bool)
    (refs : List Nat) : List Nat :=
  refs.filter fun i => libraryLogic i && !seen.contains i

private def contractTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let allowed := fun (i : Nat) => i == k || i == k+1
    let refs := [k, k+1, k+2]
    freshReads [k] allowed refs == [k+1] &&
    freshReads [k,k+1] allowed refs == [] &&
    contractTrials n k
#guard contractTrials 128 903
/- A coercion emitted by the typer is a call too. It needs exactly the
   same declaration as an explicit invocation. Both pass the library
   check. Repeated conversions add at most one new dependency. -/
private def implicitCalls (explicit : List Nat) (coercions : List Nat)
    (conversion : Nat) : List Nat :=
  if coercions.isEmpty then explicit else conversion :: explicit

theorem conversionDependency (ordinary sites : List Nat) (site conv : Nat) :
    conv ∈ implicitCalls ordinary (site :: sites) conv := by
  simp [implicitCalls]

private def conversionTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let sites := List.replicate (k % 9 + 1) k
    let allowed := fun (i : Nat) => i == k || i == k+1
    freshReads [k] allowed (implicitCalls [k] sites (k+1)) == [k+1] &&
    freshReads [k] allowed (implicitCalls [k] sites (k+2)) == [] &&
    freshReads [k] allowed (implicitCalls [k] [] (k+1)) == [] &&
    conversionTrials n k
#guard conversionTrials 128 175
/- A field handle indexes the input range, after the ordinary parameters.
   Reversing the view reorders handles, never the declaration. Code that
   cannot read field names can share a result across field renames. -/
def fieldKey (reads : Bool) (names : List String) : Nat × Option (List String) :=
  (names.length, if reads then some names else none)

def memberName (key : Nat × Option (List String)) (first handle : Nat) : Option String :=
  if first ≤ handle ∧ handle < first + key.1 then
    key.2.bind fun xs => xs[handle-first]?
  else none

theorem memberNameChecked {reads names first handle text}
    (h : memberName (fieldKey reads names) first handle = some text) :
    reads = true ∧ first ≤ handle ∧ handle < first + names.length ∧
      names[handle-first]? = some text := by
  unfold memberName at h
  split at h
  · rename_i safe
    cases reads <;> simp [fieldKey] at h
    exact ⟨rfl, safe.1, safe.2, h⟩
  · contradiction

theorem memberNameAt {xs : List String} {i : Nat} (h : i < xs.length) (base : Nat) :
    memberName (fieldKey true xs) base (base+i) = xs[i]? := by
  simp [memberName, fieldKey, h]

private def fieldNameTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let base := k % 19 + 1
    let xs := ["a", "b"]
    let ys := ["b", "a"]
    let key := fieldKey true xs
    fieldKey false xs == fieldKey false ys &&
    key != fieldKey true ys &&
    memberName key base base == some "a" &&
    memberName key base (base+1) == some "b" &&
    memberName key base (base-1) == none &&
    memberName key base (base+2) == none &&
    memberName (fieldKey false xs) base base == none &&
    fieldNameTrials n k
#guard fieldNameTrials 128 41

/- Parameter descriptors precede the field range. Even identical labels
   cannot authorize a handle from the other projection. -/
theorem distinctProjections (base i : Nat) (gs fs : List String) (g f : String)
    (hg : memberName (fieldKey true gs) base i = some g)
    (hf : memberName (fieldKey true fs) (base + gs.length) i = some f) : False := by
  have upper := (memberNameChecked hg).2.2.1
  have lower := (memberNameChecked hf).2.1
  exact Nat.not_lt_of_ge lower upper

private def parameterTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let b := k % 19
    let gs := List.replicate (k % 7) "same"
    let fs := ["same"]
    let first := b + gs.length
    memberName (fieldKey true gs) b first == none &&
    memberName (fieldKey true fs) first first == some "same" &&
    memberName (fieldKey true fs) first (first+1) == none &&
    parameterTrials n k
#guard parameterTrials 128 110

/- A quoted declaration yields its site, name and the actual typed holes.
   Sequence position has no part in computing an operand's field index.
   Only the selected sequence is consumed. Collision checks belong to
   the later publication of a complete batch. -/
structure Member where
  site : Nat
  label : String
  fields : List Nat
  deriving BEq, Repr

def readMember (first count : Nat) (m : Member) : Option Member :=
  if m.fields.all fun h => first ≤ h && h < first + count then
    some {m with fields := m.fields.map (fun h => h - first)}
  else none

theorem selectedMember {first count m out}
    (ok : readMember first count m = some out) :
    out.site = m.site ∧ out.label = m.label ∧
    out.fields = m.fields.map (fun h => h - first) ∧
    ∀ i ∈ out.fields, i < count := by
  unfold readMember at ok
  split at ok
  · rename_i valid
    cases Option.some.inj ok
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i mem
    obtain ⟨h,part,rfl⟩ := List.mem_map.mp mem
    have p := List.all_eq_true.mp valid h part
    simp at p
    omega
  · contradiction

private def memberTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (seed * 125 + 13) % 65521
    let base := k % 13 + 1
    let endIndex := k % 23 + 2
    let a : Member := ⟨0,"a",[base+endIndex,base,base+endIndex]⟩
    let b : Member := ⟨1,"b",[]⟩
    let c : Member := ⟨0,"a",[endIndex,0,endIndex]⟩
    let read := readMember base (endIndex+1)
    [b,a,a].mapM read == some [b,c,c] &&
    read {a with fields := [base-1]} == none &&
    read {a with fields := [base+endIndex+1]} == none &&
    memberTrials n k
#guard memberTrials 128 39
/- Declaration publication checks the complete batch. In particular a
   collision cannot expose a validated prefix to a later lookup. -/
def publishMembers (written : List String) (selected : List Member) :
    Option (List Member) :=
  if (written ++ selected.map Member.label).Nodup then some selected else none

theorem publishedComplete {written selected out}
    (ok : publishMembers written selected = some out) :
    out = selected ∧ (written ++ out.map Member.label).Nodup := by
  unfold publishMembers at ok
  split at ok
  · cases Option.some.inj ok
    exact ⟨rfl, by assumption⟩
  · contradiction

private def batchTrials : Nat → Nat → Bool
  | 0, _ => true
  | n+1, seed =>
    let k := (seed * 125 + 13) % 65521
    let a : Member := ⟨1,"a",[k % 7]⟩
    let b : Member := ⟨1,"b",[k % 9]⟩
    let c : Member := ⟨2,"a",[3]⟩
    publishMembers ["z"] [b,a] == some [b,a] &&
    publishMembers ["a"] [b,a] == none &&
    publishMembers [] [a,b,c] == none &&
    publishMembers [] [] == some [] &&
    batchTrials n k
#guard batchTrials 128 43
end Reference.MacroProjection
