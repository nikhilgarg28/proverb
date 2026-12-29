import Reference.Validity.WrittenRepeat

/-! Written control trees after target resolution. A nested cycle takes
an explicit pass, with fallthrough to the top already made a jump.
Scope nodes cover exactly the exits crossing that scope. -/
namespace Reference.Validity.WrittenBlock
open WrittenEffect WrittenRoute WrittenRepeat JoinFactFresh

-- spec: elab.loop.writes
inductive Block where
  | action (es : List Effect)
  | jump (exit : Exit)
  | dead
  | followed (first rest : Block)
  | branch (left right : Block)
  | scope (body : Block) (cleanup : List Effect)
  | cycle (target : Nat) (pass : Block)

variable (p : Fact)

-- spec: elab.loop.writes
def Runs : Block → Paths
  | .action es => fun r => r.exit = .next ∧ (r.clean = true ↔ Unchanged p es)
  | .jump e => fun r => r = ⟨e,true⟩
  | .dead => fun _ => False
  | .followed x y => Then (Runs x) (Runs y)
  | .branch x y => fun r => Runs x r ∨ Runs y r
  | .scope x es => Through p (Runs x) es
  | .cycle l x => ThroughLoop l (Runs x)

-- spec: elab.loop.writes
def scan : Block → List Route
  | .action es => [⟨.next,safe p es⟩]
  | .jump e => [⟨e,true⟩]
  | .dead => []
  | .followed x y => WrittenRoute.seq (scan x) (scan y)
  | .branch x y => scan x ++ scan y
  | .scope x es => close p (scan x) es
  | .cycle l x => cycles l (scan x)

-- spec: elab.loop.writes
theorem paths (x : Block) : Exact (scan p x) (Runs p x) := by
  induction x with
  | action es =>
    rintro ⟨e,b⟩
    simp only [scan,List.mem_singleton,Route.mk.injEq,Runs]
    rw [Bool.eq_iff_iff (a := b),safe_iff]
  | jump e => intro r; simp [scan,Runs]
  | dead => intro r; simp [scan,Runs]
  | followed x y ih jh => rw [scan,Runs]; exact sequence ih jh
  | branch x y ih jh => rw [scan,Runs]; exact choice ih jh
  | scope x es ih => rw [scan,Runs]; exact cleanup p ih es
  | cycle l x ih => rw [scan,Runs]; exact unbounded l ih

end Reference.Validity.WrittenBlock
