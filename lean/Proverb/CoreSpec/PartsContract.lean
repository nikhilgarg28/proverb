import Proverb.ProofKernel

/-!
The proposition justified by a structural certificate. A transparent
library definition with another meaning must not acquire an introduction
rule just because it is named `coerces`. Describe its interface over the
proof kernel's own vocabulary. No selection of a route or proof search
takes place here. The theorem statements about len and get identify
the two ordinary library operations used by the slice laws.
-/
namespace Proverb.CoreSpec.PartsContract
open ProofKernel
private abbrev T := Term
private def c (s : String) (ls : List Univ := []) : T := .constant s ls
private def n (i : Nat) : T := .nat (toString i)
private def b (i : Nat) : T := .bound i
private def ap (f : T) (xs : List T) := xs.foldl Term.app f
private def fn (s : String) (xs : List T) := ap (c s) xs
private def conj (p q : T) := fn "And" [p,q]
private def eq (ty x y : T) := ap (c "Eq" [1]) [ty,x,y]
private def lt (x y : T) := fn "Nat.le" [fn "Nat.succ" [x], y]
private def list (i : Nat) := ap (c "List" [1]) [b i]
private def maxSize (w : Nat) := n (2 ^ (w - 1) - 1)
private def layout (w : Nat) := fn "Layout" [maxSize w]
private def observe (w : Nat) (op : String) (i : Nat) : T :=
  .app (.lam (layout w) (fn ("Layout." ++ op) [maxSize w,b 0])) (b i)
private def mem (s : String) := "foundation::mem::" ++ s
private def logic (s : String) := "foundation::logical::" ++ s
private def ty : T := .sort 1

-- The first variable of an ordinary type parameter is its snapshot.
-- Its model, projection, layout and four exact type keys follow.
private def params (w : Nat) : List T :=
  [ty, ty, .pi (b 1) (b 1), layout w] ++ List.replicate 4 (.pi ty (c "ExactType"))
private def args (i : Nat) := (List.range 8).map fun d => b (i - d)
private def rel (name : String) (i j : Nat) (vs : List T := []) :=
  fn (mem name) (args i ++ args j ++ vs)

private def range (w i : Nat) : T :=
  .lam (list i) (fn ("u" ++ toString w ++ ".fits") [ap (c "List.length" [1]) [b (i+1),b 0]])
private def slice (w i : Nat) := ap (c "PSigma" [1,0]) [list i, range w i]
private def elements (w i : Nat) := ap (c "PSigma.fst" [1,0]) [list i, range w i, b 0]
private def snapshots (w i x : Nat) :=
  ap ((params w).foldr Term.lam (.lam (slice w 7) (elements w 8))) (args i ++ [b x])
private def count (w i x : Nat) := ap (c (logic "len") [1]) [b i,snapshots w i x]
private def atIndex (w i x k h : Nat) :=
  ap (c (logic "get") [1]) [b i,snapshots w i x,b k,b h]

-- Matching a slice uses its own keys and the map of the element
-- projection over the list, even at zero stride.
private def sliceArgs (w i : Nat) : List T :=
  let f : T := .lam (b (i+4)) (.app (b (i+3)) (b 0))
  let cons := ap (c "List.Cons" [1]) [b (i+3), .app f (b 2), b 0]
  let proj := ap (c "List.rec" [1, 1]) [b (i+1), .lam (list (i+1)) (list (i+1)),
    ap (c "List.Nil" [1]) [b i], .lam (b (i+1)) (.lam (list (i+2)) (.lam (list (i+2)) cons)),
    elements w (i+1)]
  -- an address, which is never null, and a length (`layout.spare`)
  let descriptor := fn "Layout.spared" [maxSize w, fn "Layout.niche" [n 0, n (w/8), n 1, c "Bool.false"],
    fn "Layout.make" [maxSize w, n (Nat.log2 (w/8)), n 2]]
  let key := fun k t => fn "ExactType.Apply" [fn "ExactType.Name" [n k], t]
  let a := key 10 (.app (b (i-3)) (b 0))
  [slice w i, list (i-1), .lam (slice w i) proj,
   fn "Layout.slice" [maxSize w, b (i-3), descriptor],
   .lam ty a, .lam ty (key 1 a), .lam ty (key 4 (.app (b (i-5)) (b 0))), .lam ty (key 3 a)]

private def iffAt (p q : Nat → T) := conj (.pi (p 0) (q 1)) (.pi (q 0) (p 1))
private def each (w : Nat) : T :=
  let whole := fun name i j vs =>
    fn (mem name) (sliceArgs w i ++ sliceArgs w j ++ vs)
  let takes := iffAt
    (fun d => whole "takes" (16+d) (8+d) [b d])
    (fun d => .pi (c "Nat") (.pi (lt (b 0) (count w (17+d) (1+d)))
      (rel "takes" (18+d) (10+d) [atIndex w (18+d) (2+d) 1 0])))
  let same := iffAt
    (fun d => whole "same_parts" (17+d) (9+d) [b (1+d), b d])
    (fun d => conj (eq (c "Nat") (count w (17+d) (1+d)) (count w (9+d) d))
      (.pi (c "Nat") (.pi (lt (b 0) (count w (18+d) (2+d)))
        (.pi (lt (b 1) (count w (11+d) (2+d)))
          (rel "same_parts" (20+d) (12+d)
            [atIndex w (20+d) (4+d) 2 1, atIndex w (12+d) (3+d) 2 0])))))
  conj (.pi (slice w 15) takes) (.pi (slice w 15) (.pi (slice w 8) same))

private def move (w : Nat) : T :=
  let pair := rel "same_parts" 20 12 [b 4,b 0]
  let witness := ap (c (logic "Exists") [1]) [b 11,.lam (b 11) pair]
  let image := rel "reinterprets" 21 13 [b 5,b 1]
  [b 15,observe w "in_range" 13,observe w "in_range" 6,rel "takes" 18 10 [b 2]].foldr
    Term.pi (conj witness (.pi (b 11) (.pi pair image)))
private def compatibility (w : Nat) :=
  let same := fun op => eq (c "Nat") (observe w op 12) (observe w op 4)
  let fits := conj (same "size") (same "align")
  let pair := fun op => [rel op 15 7, rel op 7 15]
  let laws := ["each", "structural_move", "structural_returns"].flatMap pair
  laws.foldl conj (conj (conj (rel "matched" 15 7) (rel "matched" 7 15)) fits)

-- The two bridges are generic over the level of the elements.
private def reading : T :=
  let u := Univ.param 0
  let x := ap (c "List.get" [u]) [b 4,b 3,b 2,b 1]
  let y := ap (c (logic "get") [u]) [b 4,b 3,b 2,b 0]
  [.sort u, .app (c "List" [u]) (b 0), c "Nat", lt (b 0) (ap (c "List.length" [u]) [b 2,b 1]),
    lt (b 1) (ap (c (logic "len") [u]) [b 3,b 2])].foldr Term.pi (ap (c "Eq" [u]) [b 4,x,y])

def existsType : T := .pi (.sort (.param 0)) (.pi (.pi (b 0) (.sort 0)) (.sort 0))
def witnessType : T :=
  [.sort (.param 0), .pi (b 0) (.sort 0), b 1, .app (b 1) (b 0)].foldr Term.pi (ap (c (logic "Exists") [.param 0]) [b 3,b 2])

-- For the opaque relations only the statement is available. For
-- transparent definitions both the telescope and the value must agree.
def signature (w : Nat) : List (String × T × Option T) :=
  let spec := fun (name : String) (values : List T) (body : Option T) =>
    let ds := params w ++ params w ++ values
    (mem name, ds.foldr Term.pi (.sort 0), body.map (ds.foldr Term.lam ·))
  let xy := [b 15,b 8]
  let image := conj (rel "related" 17 9 [b 1,b 0])
    (.pi (b 9) (.pi (rel "related" 18 10 [b 2,b 0]) (eq (b 11) (b 2) (b 1))))
  let same := conj (rel "image" 17 9 [b 1,b 0]) (rel "image" 9 17 [b 0,b 1])
  let back := Term.pi (.pi (b 7) (rel "takes" 8 16 [b 0])) (rel "returns" 16 8)
  let u := Univ.param 0
  let len := Term.pi (.sort u) (.pi (.app (c "List" [u]) (b 0)) (eq (c "Nat") (ap (c "List.length" [u]) [b 1,b 0])
    (ap (c (logic "len") [u]) [b 1,b 0])))
  [spec "matched" [] none, spec "takes" [b 15] none, spec "returns" [] none,
   spec "related" xy none, spec "reinterprets" xy none,
   spec "image" xy (some image), spec "same_parts" xy (some same),
   spec "each" [] (some (each w)), spec "structural_move" [] (some (move w)),
   spec "structural_returns" [] (some back), spec "coerces" [] (some (compatibility w)),
   (logic "length_is_len", len, none), (logic "read_is_get", reading, none)]
end Proverb.CoreSpec.PartsContract

namespace Proverb.CoreSpec.PartsContract
open ProofKernel

/-- A logical bridge is a checked theorem. For a primitive proposition
require opacity. For the laws of a match check the entire open formula,
including the arguments under every binder. -/
def installed (w : Nat) (ds : List Definition) (decls : List Inductive) : Bool := Id.run do
  unless w == 32 || w == 64 do return false
  let some ex := decls.find? (·.name == logic "Exists") | return false
  let [ctor] := ex.ctors | return false
  unless ex.params == 2 && ex.type == existsType &&
      ctor.name == logic "Exists.Witness" && ctor.type == witnessType do return false
  for (name, t, body) in signature w do
    let some d := ds.find? (·.name == name) | return false
    unless d.type == t do return false
    match body with
    | some value => if d.opaqueBody || d.value != value then return false
    | none => unless d.opaqueBody || name.startsWith "foundation::logical::" do return false
  return true

end Proverb.CoreSpec.PartsContract
