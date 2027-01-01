import Reference.MacroDependencies
import Reference.MacroProgram

/-! Provisional concrete implementation heads for the declaring-call audit.
The caller supplies the checked registration. These heads are for method
lookup only. They are not evidence of successful placement or proof. -/
namespace Reference.MacroStage
open Reference.Types

def provisional (w : World) (tb : Founded.Tables) (producer : FnSig)
    (subject : String) : Except String TraitInstance := do
  unless deriveProducer w producer do throw "expected a derive producer"
  let .adt k _ := producer.params[0]!.ty | throw "expected a subject view"
  unless w.lang["macros.struct"]? == some k do throw "expected a struct producer"
  let g := producer.generics[0]!
  unless g.boundNodes.isEmpty || (g.boundNodes.size == 1 && genericMaybeLinear w.files[producer.file]! g) do
    throw "the provisional struct audit requires an unconstrained subject"
  let some output := producer.outputTrait | throw "missing implementation result"
  let some a := w.adts[subject]? | throw "unknown subject"
  let tf := w.files[a.file]!
  let f := tf.src
  let some bounds := f.child a.node "Bounds" | throw "no derives"
  let #[site] := (f.nodes bounds).filter (fun b => Id.run do
    if f.has b "Bang" || f.has b "DeriveArgs" then return false
    let some path := f.child b "PathType" | return false
    let some name := (segments f path).1.back? | return false
    let some (.item key) := tf.names[name]? | return false
    return key == output.key) | throw "expected one matching derive"
  let app := { output with receiver := Ty.adt subject [] }
  if w.instances.any (·.application == app) then throw "duplicate implementation"
  let p ← MacroProgram.compile w tb producer
  let ((.returned (.made tag _), _), log) ← p.run [.fields a.fields.size, .code]
    | throw "expected an implementation handle"
  discard <| MacroFields.check w tb producer subject 2 p.sites log #[]
  let first := 2 + a.fields.size
  for (base,source) in p.sources do
    if tag < first + base then continue
    let some layout := source.layouts[tag - (first + base)]? | continue
    let some node := source.file.src.child layout.node "ImplItem" | throw "expected an impl quote"
    let some file := w.byPath[s!"{source.file.pkg}/{source.file.path}"]? | throw "unknown template file"
    return { application := app, generics := #[], file, node, deriveSite := some (a.file,site) }
  throw "unknown implementation handle"

/-- Recheck in the batch lookup environment, even for producers that
no derive selected. The ordinary checker owns all call resolution. -/
def inspect (w : World) (batch : Array TraitInstance) : Except String MacroDependencies.Audit := do
  let w := { w with instances := w.instances ++ batch }
  let tb := Founded.tables w
  let (w,_) := Founded.prepare w tb
  let mut methods := #[]
  for sig in w.fns do
    unless sig.outputTrait.isSome do continue
    let checked ← MacroQuotes.checkProducer w tb sig
    methods := methods ++ checked.quotedMethods
  MacroDependencies.audit w tb methods

end Reference.MacroStage
