import Reference.FinishLower

/-! Coverage of the rule sites for owned aggregate syntax. The premises
are the lookups made before entering each site. A failing check still
contributes its key. No premise assumes the site accepted the program. -/
namespace Reference.Shared.AggregateRules
open Proverb.CoreSpec

def keys (cs : List (String × Claims α)) : List String :=
  cs.flatMap fun (_,c) => c.checks.map Prod.fst ++ c.answers.map Prod.fst ++ c.permits

/-- Even a permit and a check for the same part count as two providers.
This is stronger than allowing two answers when the values agree. -/
def complete (rules : List (Rule ι α)) (input : ι) (required : List String) : Prop :=
  let provided := keys (RuleSite.claims allRules input rules)
  decide provided.Nodup = true ∧ required.all provided.contains

theorem uniqueAndCovered (rules : List (Rule ι α)) (input : ι) (required : List String)
    (h : complete rules input required) :
    let provided := keys (RuleSite.claims allRules input rules)
    provided.Nodup ∧ ∀ p ∈ required, p ∈ provided := by
  obtain ⟨unique,covered⟩ := h
  exact ⟨of_decide_eq_true unique,fun p hp =>
    List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp)⟩

variable (w : World) (env : Names)

theorem patternCount (n m : Nat) (rest : Bool) :
    complete typingRules ⟨.patternCount n m rest,w,env,true⟩ ["pattern count"] := by constructor <;> rfl

theorem ignoredParts (ts : List Ty) :
    complete typingRules ⟨.ignoredParts ts,w,env,true⟩ ["discardable parts"] := by constructor <;> rfl

theorem matchCases (t : String) (ps : List EnumPattern) :
    complete typingRules ⟨.enumMatch t ps,w,env,true⟩
      ["distinct variant arms","all variants covered"] := by constructor <;> rfl

theorem variant (t v : String) (args : List Atom) :
    complete typingRules ⟨.atom (.variant t v args),w,env,true⟩ ["payload count"] := by constructor <;> rfl

theorem agreement (a b : Option Ty) :
    complete typingRules ⟨.expect a b,w,env,true⟩ ["type agreement"] := by constructor <;> rfl

theorem record (t : String) (fs : List (String × Atom)) (found : w.records.lookup t = some d) :
    complete typingRules ⟨.atom (.record t fs),w,env,true⟩ ["literal fields"] := by
  change complete [typesStructLiteral] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,typesStructLiteral,found]
  constructor <;> rfl

theorem call (f : String) (args : List (Mode × Option Ty)) (found : w.functions.lookup f = some h) :
    complete typingRules ⟨.call f args,w,env,true⟩ ["call result type","argument modes and types"] := by
  change complete [valuesModesCallSite] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,valuesModesCallSite,found]
  constructor <;> rfl

variable {T L : Type} [Connectives L] (K : Logic T L) (s : Context T L)

theorem enumArm (ty : CTy T L) (binds moves : Bool) :
    complete (sourceRules K) ⟨.enumArm ty binds moves,w,s⟩ ["owned payload access","arm payload"] := by constructor <;> rfl

theorem assignment (x f : String) :
    complete (sourceRules K) ⟨.assignLocal x,w,s⟩ ["assignment permitted"] ∧
    complete (sourceRules K) ⟨.assignField x f,w,s⟩ ["moved field destination"] := by
  constructor <;> constructor <;> rfl

theorem cleanup (x : String) (n : Nat) :
    complete (sourceRules K) ⟨.cleanupRoot x,w,s⟩ ["drop action"] ∧
    complete (sourceRules K) ⟨.scopeExit n,w,s⟩ ["locals to end"] := by
  constructor <;> constructor <;> rfl

theorem returnLoans :
    complete (sourceRules K) ⟨.returnLoans,w,s⟩ ["borrowed parameters restored"] := by
  constructor <;> rfl

theorem ownedPattern (x : String) (pat : LetPlacePattern)
    (found : s.flow.lookup x = some ⟨ty,.owned,c⟩) :
    complete (sourceRules K) ⟨.letPlace x pat,w,s⟩ ["ignored parts"] ∧
    complete (sourceRules K) ⟨.matchPlace x pat,w,s⟩ ["ignored parts"] := by
  constructor
  · change complete [opsPatLetPlace] _ _
    simp only [complete,RuleSite.claims,List.filter_cons,allRules,Bool.true_and,opsPatLetPlace,found]
    constructor <;> rfl
  · change complete [valuesMatchMove] _ _
    simp only [complete,RuleSite.claims,List.filter_cons,allRules,Bool.true_and,valuesMatchMove,found]
    constructor <;> rfl

theorem field (x f : String) (found : s.flow.lookup x = some owner)
    (table : w.fields owner.ty = some fs) (member : fs.lookup f = some ty) :
    complete (sourceRules K) ⟨.field x f,w,s⟩ ["field mode","owned field access","local content"] := by
  change complete [valuesOpenOwned,valuesOpenMove,valuesOpenUse,typesStruct] _ _
  cases mode : w.copies ty <;>
    cases available : (valuesOpenUse.applies (⟨.field x f,w,s⟩ : SourceInput T L)) <;>
    simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,available,valuesOpenOwned,
      valuesOpenMove,typesStruct,found,Option.bind_eq_bind,Option.bind_some,table,member,mode,
      Option.any_some,Bool.not_true,Bool.not_false] <;>
    constructor <;> rfl

omit [Connectives L] in
theorem dropField [DecidableEq T] (x : String) (path : List String)
    (found : s.flow.lookup x = some ⟨ty,.owned,c⟩) (whole : wholePart c path = true) :
    complete (lowerRules K) ⟨.dropField x path,s.flow⟩ ["drop place"] := by
  change complete [valuesDrop] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,valuesDrop,found,whole]
  constructor <;> rfl

theorem bind (x : String) :
    complete (sourceRules K) ⟨.bind x,w,s⟩ ["initialized local"] := by constructor <;> rfl

omit [Connectives L] in
theorem wholeDrop [DecidableEq T] (x : String)
    (found : s.flow.lookup x = some ⟨ty,.owned,.whole v⟩) :
    complete (lowerRules K) ⟨.drop x,s.flow⟩ ["drop place"] := by
  change complete [valuesDrop] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,valuesDrop,found]
  constructor <;> rfl

theorem nestedType (x : String) (path : List String)
    (known : atomType w env (.nested x path) = some ty) :
    complete typingRules ⟨.atom (.nested x path),w,env,true⟩ ["expression type"] := by
  change complete [valuesPlace] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,valuesPlace,known]
  constructor <;> rfl

theorem recordCopy (t : String) (found : w.records.lookup t = some d) :
    complete typingRules ⟨.record t,w,env,true⟩ ["Copy declaration"] := by
  change complete [typesClassCopy] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,typesClassCopy,found]
  constructor <;> rfl

theorem enumCopy (t : String) (found : w.enums.lookup t = some d) :
    complete typingRules ⟨.enumDecl t,w,env,true⟩ ["Copy declaration"] := by
  change complete [typesClassCopy] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    ↓reduceIte,typesClassCopy,found]
  constructor <;> rfl

theorem movedField (x f : String)
    (found : s.flow.lookup x = some ⟨owner,m,.opened fields ob⟩)
    (missing : fields.lookup f = some (ty,.moved))
    (table : w.fields owner = some fs) (member : fs.lookup f = some ty) :
    complete (sourceRules K) ⟨.field x f,w,s⟩ ["initialized field"] := by
  change complete [valuesOpenOwned,valuesOpenMove,valuesOpenUse,typesStruct] _ _
  cases mode : w.copies ty <;>
    simp only [complete,RuleSite.claims,List.filter_cons,allRules,Bool.true_and,↓reduceIte,
      valuesOpenUse,missing,valuesOpenOwned,valuesOpenMove,typesStruct,found,Option.bind_eq_bind,
      Option.bind_some,table,member,mode,Option.any_some,Bool.not_true,Bool.not_false] <;>
    constructor <;> rfl

theorem localValue (x : String) (found : s.flow.lookup x = some ⟨ty,m,.whole v⟩) :
    complete (sourceRules K) ⟨.place x true,w,s⟩ ["value mode","local content"] := by
  change complete [valuesOpenJoin,valuesModesBare,valuesMoved,valuesOpenClose,valuesLocal] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    valuesOpenJoin,valuesModesBare,valuesMoved,valuesOpenClose,valuesLocal,moved,found,
    Option.any_some,isPartial,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  constructor <;> rfl

theorem partialRead (x : String) (found : s.flow.lookup x = some ⟨ty,m,.opened fs ob⟩)
    (partialValue : isPartial (.opened fs ob) = true) :
    complete (sourceRules K) ⟨.place x false,w,s⟩ ["whole place"] := by
  change complete [valuesOpenJoin,valuesModesBare,valuesMoved,valuesOpenClose,valuesLocal] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,allRules,Bool.true_and,
    valuesOpenJoin,valuesModesBare,valuesMoved,valuesOpenClose,valuesLocal,moved,found,
    Option.any_some,partialValue,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  constructor <;> rfl

theorem holds (edges : At (Flow T L)) :
    complete (sourceRules K) ⟨.holdEdges edges,w,s⟩ ["holds at exit"] := by
  constructor <;> rfl

theorem join (site : JoinState.Site) (edges : At (Flow T L))
    (seen : arrivingShapes w s.flow edges = some arrivals) :
    complete (sourceRules K) ⟨.join site edges,w,s⟩ ["join agreement","unavailable locals"] := by
  change complete [valuesOpenJoin] _ _
  simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
    valuesOpenJoin,seen,Option.isSome_some,Bool.true_or,↓reduceIte]
  constructor <;> rfl

theorem mismatch (site : JoinState.Site) (edges : At (Flow T L))
    (refused : partialJoinMismatch refusedPartialJoin w s.flow edges = true) :
    complete (sourceRules K) ⟨.join site edges,w,s⟩ ["join agreement"] := by
  change complete [valuesOpenJoin] _ _
  cases shapes : arrivingShapes w s.flow edges <;>
    simp only [complete,RuleSite.claims,List.filter_cons,List.map_cons,allRules,Bool.true_and,
      valuesOpenJoin,shapes,refused,Bool.or_true,↓reduceIte] <;> constructor <;> rfl

theorem loopAndJoin (writes unavailable : List String) (way : Direction) :
    complete (sourceRules K) ⟨.joinLocals writes unavailable,w,s⟩ ["listed roots"] ∧
    complete (sourceRules K) ⟨.loop writes,w,s⟩ ["loop writes"] ∧
    complete (sourceRules K) ⟨.transfer way,w,s⟩ ["loop target"] := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

-- Negative controls exercise the two independent failure modes.
#guard !(decide (keys (RuleSite.claims allRules
  (⟨.patternCount 1 2 false,{},[],true⟩ : TypeInput) [opsPatForms,opsPatForms])).Nodup)
#guard !(RuleSite.covered "pattern count" (RuleSite.claims allRules
  (⟨.patternCount 1 2 false,{},[],true⟩ : TypeInput) (typingRules.filter (·.id != "ops.pat.forms"))))

end Reference.Shared.AggregateRules
