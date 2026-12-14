import Reference.Organization.Manifest
import Reference.Organization.Builtins
import Reference.Organization.Features
import Reference.Organization.Reuse
import Reference.Organization.NativeBuild

namespace Reference.Organization.Checks
open Reference.Organization

#guard unapprovedTrustEdges [] [⟨"app", "sensors", false, false⟩] == []
#guard unapprovedTrustEdges ["hal"]
  [⟨"app", "sensors", false, false⟩, ⟨"sensors", "hal", false, true⟩] ==
    [("app", "sensors", ["sensors", "hal"])]
#guard unapprovedTrustEdges ["hal"]
  [⟨"app", "sensors", false, true⟩, ⟨"sensors", "hal", false, false⟩] ==
    [("sensors", "hal", ["hal"])]
#guard unapprovedTrustEdges ["hal"]
  [⟨"app", "sensors", false, true⟩, ⟨"sensors", "hal", false, true⟩] == []
#guard unapprovedTrustEdges ["sensors-lib"]
  [⟨"app", "sensors-bin", false, false⟩, ⟨"sensors-bin", "sensors-lib", true, false⟩] ==
    [("app", "sensors-bin", ["sensors-bin", "sensors-lib"])]

def normal : Configuration := ⟨[.flag "test", .flag "unix", .value "feature" "fast"], [.flag "unix"]⟩
def testing : Configuration := { normal with enabled := .flag "test" :: normal.enabled }

#guard evaluate normal (.all []) matches .ok true
#guard evaluate normal (.any []) matches .ok false
#guard evaluate normal (.any [.literal true, .atom (.flag "typo")]) matches .error (.unknown _)
#guard evaluate normal (.atom (.value "feature" "typo")) matches .error (.unknown _)
#guard selectAttributes normal .literalField [.cfgAttr (.literal true) [.cfg (.literal false)]]
  matches .ok ⟨_, false⟩
-- RFC 0050 C1′: a gate inside a signature, written or supplied, in every configuration
#guard selectAttributes normal .field [.cfgAttr (.literal true) [.cfg (.literal false)]]
  matches .error .signatureGate
#guard selectAttributes normal .parameter [.cfgAttr (.literal false) [.cfg (.literal true)]]
  matches .error .signatureGate
#guard selectAttributes testing .typeElement [.cfg (.atom (.flag "test"))]
  matches .error .signatureGate
#guard selectAttributes normal .traitMember [.cfg (.atom (.flag "typo"))]
  matches .error (.unknown _)
#guard selectAttributes normal .item [.cfg (.literal false)] matches .ok ⟨_, false⟩
#guard selectAttributes normal .contract [.cfg (.literal true)] matches .error .badPlacement
#guard selectAttributes normal .module [.cfgAttr (.literal false) [.cfg (.atom (.flag "typo"))]]
  matches .error (.unknown _)
#guard
  selectForm normal true (.form .module "inactive" [.cfg (.literal false)] {}
    [.form .field "x" [.cfg (.atom (.flag "typo"))] {} []]) matches .error (.unknown _)
#guard
  selectForm normal true (.form .expression "if" [] {} [.cfgValue (.literal false),
    .form .expression "body" [] {} []]) matches .ok (some (.form _ _ _ _
      [.boolValue false, .form _ "body" _ _ []]))
#guard selectForm normal true (.form .function "hidden" [.test .no] {} []) matches .ok none
#guard selectForm testing true (.form .function "registered" [.test .no] {terminates := true} [])
  matches .ok (some (.form _ _ _ true []))
-- an ignored test is still a test: it is discovered and checked
#guard selectForm testing true
  (.form .function "slow" [.test (.yes (some "slow"))] {terminates := true} [])
  matches .ok (some (.form _ _ _ true []))
#guard selectForm testing true (.form .localFunction "lost" [.test .no] {terminates := true} [])
  matches .error .invalidTest
#guard selectForm testing true (.form .function "takesArgs" [.test .no]
    {ordinaryParameters := 1, terminates := true} []) matches .error .invalidTest
#guard selectForm testing true (.form .function "wrongReturn" [.test .no] {} [])
  matches .error .invalidTest

#guard selectForm testing true (.form .function "unsatisfied" [.test .no]
    { needsHarnessInput := true, terminates := true } []) matches .error .invalidTest
#guard childOutcome .success (.report .passed) == .passed
#guard childOutcome .success (.report (.failed "custom")) == .failed "custom"
#guard childOutcome .success .absent == .failed "missing or malformed test outcome"
#guard childOutcome .success .malformed == .failed "missing or malformed test outcome"
#guard childOutcome .signaled (.report .passed) == .failed "abnormal child exit"
#guard childOutcome .timedOut (.report .passed) == .failed "timeout"
#guard childOutcome .spawnFailed .absent == .infrastructureFailure
#guard childOutcome .success (decodeTestFrame [70, 2, 1, 0, 0]) == .failed "error code 258"
#guard childOutcome .success (decodeTestFrame [70, 2, 1, 0]) == .failed "missing or malformed test outcome"
#guard childOutcome .success (decodeTestFrame [80, 10, 0]) == .failed "missing or malformed test outcome"
#guard childOutcome .signaled (decodeTestFrame [70, 2, 1, 0, 0]) == .failed "abnormal child exit"
#guard capturePrefix 2 [65, 66] == ([65, 66], false)
#guard capturePrefix 2 [65, 66, 67] == ([65, 66], true)
#guard capturePrefix 2 [68] == ([68], false)
#guard numericReport none == (0, 0)
#guard numericReport (some 0) == (1, 0)
#guard numericReport (some 4294967295) == (1, 4294967295)
#guard targetFamilyOptions ["unix", "wasm"] ==
  [.value "target_family" "unix", .flag "unix", .value "target_family" "wasm"]
#guard targetFamilyOptions ["windows"] == [.value "target_family" "windows", .flag "windows"]
#guard selectSlot true false matches .ok false
#guard selectSlot false false matches .error .badPlacement
#guard selectSlot false true matches .ok true
private def coreCheckRevision : CoreCheckRevision :=
  ⟨⟨"target", "compiler", [.flag "test"]⟩, "declarations", "body",
    [("used", .revision "api-v1")]⟩
#guard reusableCoreCheck coreCheckRevision coreCheckRevision
#guard reusableCoreCheck coreCheckRevision { coreCheckRevision with
  signatures := [("unrelated", .revision "api-v2"), ("used", .revision "api-v1")] }
#guard !reusableCoreCheck coreCheckRevision { coreCheckRevision with
  signatures := [("used", .revision "api-v2")] }
#guard !reusableCoreCheck coreCheckRevision { coreCheckRevision with signatures := [] }
#guard !reusableCoreCheck coreCheckRevision { coreCheckRevision with functionRevision := "edit" }
#guard !reusableCoreCheck coreCheckRevision { coreCheckRevision with declarationRevision := "impl" }
#guard !reusableCoreCheck coreCheckRevision {
  coreCheckRevision with context := { coreCheckRevision.context with options := [] } }

#guard resolveBuiltin ["assert_eq"] == some .assertEq
#guard resolveBuiltin ["abort"] == some .abort
#guard resolveBuiltin ["std", "abort"] == none
#guard resolveBuiltin ["example", "assert"] == none
#guard resolveBuiltin ["println"] == none
#guard assertionEvents true false true ==
  [.evaluateOperand 0, .evaluateOperand 1, .compare, .evaluateMessage, .formatFailure, .abort]
#guard assertionEvents false true true == [.evaluateOperand 0]
#guard validAssertionMessage ⟨.formatLiteral, [.insideMessage], true⟩
#guard !(validAssertionMessage ⟨.staticString, [.outsideMessage], true⟩)
#guard !(validAssertionMessage ⟨.other, [], true⟩)
#guard selectDebug false ⟨true, true, true⟩ == some false
#guard selectDebug false ⟨true, true, false⟩ == none
#guard selectDebug false ⟨true, false, true⟩ == none

#guard inheritMetadata [("readme", .text "docs.md")] "readme" matches .ok (.text "docs.md")
#guard inheritMetadata [("name", .text "app")] "name" matches .error (.notInheritable "name")
#guard inheritMetadata [("authors", .text "A")] "authors" matches .error (.invalidType "authors")
#guard inheritMetadata [] "version" matches .error (.undefined "version")

def ordinaryCall : ItemReplay := ⟨"body-v1", "host", "compiler-v1",
  [(.signature "helper", .revision "api-v1"), (.nameBucket "m" "fast" "value", .absent)]⟩
def proofOpening : ItemReplay := { ordinaryCall with
  queries := (.openedBody "helper", .revision "body-v1") :: ordinaryCall.queries }
def afterBodyEdit : QueryKey → Option Observation
  | .signature "helper" => some (.revision "api-v1")
  | .openedBody "helper" => some (.revision "body-v2")
  | .nameBucket "m" "fast" "value" => some .absent
  | _ => none

#guard reusableItem ordinaryCall "body-v1" "host" "compiler-v1" afterBodyEdit
#guard !(reusableItem proofOpening "body-v1" "host" "compiler-v1" afterBodyEdit)
#guard !(reusableItem ordinaryCall "body-v2" "host" "compiler-v1" afterBodyEdit)
#guard !(reusableItem ordinaryCall "body-v1" "host" "compiler-v1" fun
  | .nameBucket .. => some (.revision "now-visible")
  | q => afterBodyEdit q)
#guard !(reusableItem ordinaryCall "body-v1" "host" "compiler-v1" fun
  | .nameBucket .. => none
  | q => afterBodyEdit q)
#guard !(sameArtifactContext ⟨"host", "compiler-v1", []⟩
  ⟨"host", "compiler-v1", [.flag "test"]⟩)

def moduleSignature : ModuleSignatureRevision := ⟨"forms", "imports-and-types", "anchors"⟩
#guard reusableModuleSignature moduleSignature moduleSignature
#guard !(reusableModuleSignature moduleSignature { moduleSignature with anchors := "shifted" })
#guard !(reusableModuleSignature moduleSignature { moduleSignature with environment := "new-import" })

def sourceBody : BodyCheckRevision :=
  ⟨"relative-tree", "layouts-and-impls", [("callee", .revision "u32")]⟩
#guard reusableBodyCheck sourceBody sourceBody
#guard !(reusableBodyCheck sourceBody { sourceBody with bindingResults := [("callee", .revision "u64")] })
#guard !(reusableBodyCheck sourceBody { sourceBody with environment := "new-impl" })

def sourceCertificate : SourceCertificateRevision :=
  ⟨"source-1", "logical-prefix-1", "condition-1"⟩
#guard reusableSourceCertificate sourceCertificate sourceCertificate
#guard !(reusableSourceCertificate sourceCertificate { sourceCertificate with admittedDefinitions := "changed-definition" })
#guard !(reusableSourceCertificate sourceCertificate { sourceCertificate with obligationInputs := "changed-callee" })

def pinnedC : ToolchainRecord := ⟨"linux/amd64", "c", "compiler-v1", "image-v1"⟩
#guard selectToolchain [("release", pinnedC)] "release" "linux/amd64" "c" "compiler-v1" == some pinnedC
#guard selectToolchain [("release", pinnedC)] "release" "linux/amd64" "c" "compiler-v2" == none
#guard selectToolchain [("release", pinnedC)] "release" "linux/arm64" "c" "compiler-v1" == none

#guard oneProviderPerIdentity [("tls", "a"), ("tls", "a"), ("crypto", "b")]
#guard !(oneProviderPerIdentity [("tls", "a"), ("tls", "b")])

def app : ModuleId := ⟨"app", []⟩
def a : ModuleId := ⟨"app", ["a"]⟩
def child : ModuleId := ⟨"app", ["a", "child"]⟩
def b : ModuleId := ⟨"app", ["b"]⟩
def foreignCrate : ModuleId := ⟨"bin", ["a"]⟩

#guard (Visibility.within a).permits child
#guard !(Visibility.within a).permits app
#guard !(Visibility.within a).permits b
#guard !(Visibility.within a).permits foreignCrate
#guard restrict child a == some (.within a)
#guard restrict child b == none

#guard visibilityAt child (.restricted none ["a"]) == some (.within a)
#guard visibilityAt child (.restricted (some 1) []) == some (.within a)
#guard visibilityAt child (.restricted (some 1) ["child"]) == some (.within child)
#guard visibilityAt child (.restricted (some 3) []) == none
#guard visibilityAt child (.restricted none ["b"]) == none
#guard visibilityAt a (.restricted (some 0) ["child"]) == none
#guard (Visibility.within a).intersect (.within child) == some (.within child)

#guard orphanCheck "app" "app" .other [] matches .ok ()
#guard orphanCheck "app" "wire" (.nominal "app") [] matches .ok ()
#guard orphanCheck "app" "wire" (.nominal "wire") [.nominal "app"] matches .ok ()
#guard orphanCheck "app" "wire" (.nominal "wire") [.nominal "wire", .nominal "app"]
  matches .ok ()
#guard orphanCheck "app" "wire" (.nominal "wire") [.parameter "T", .nominal "app"]
  matches .error (.uncoveredParameter "T")
#guard orphanCheck "app" "wire" (.nominal "sibling") [.nominal "wire"]
  matches .error .foreignHead
#guard orphanCheck "app" "wire" (.nominal "app") [.parameter "T"] matches .ok ()

def signatureChain : List SignatureRef :=
  [⟨"visible", "hidden-module-type"⟩, ⟨"hidden-module-type", "wire-type"⟩,
    ⟨"wire-type", "hidden-module-type"⟩, ⟨"unused", "implementation-dependency"⟩]
#guard exposedDeclarations ["visible"] signatureChain == ["visible", "hidden-module-type", "wire-type"]
#guard exposedDeclarations ["hidden-module-type"] signatureChain == ["hidden-module-type", "wire-type"]
#guard exposedDeclarations [] signatureChain == []

def associatedReferences : List SignatureRef :=
  [⟨"new", "hidden-value"⟩, ⟨"hidden-impl", "associated-type"⟩,
   ⟨"associated-type", "associated-field"⟩, ⟨"other-impl", "hidden-property"⟩]
def clientImpls : List ExposureImpl :=
  [⟨"hidden-impl", ["hidden-value", "trait"]⟩, ⟨"other-impl", ["unused-value", "trait"]⟩]
#guard (publicSurface ["new", "trait"] associatedReferences clientImpls).contains "associated-field"
#guard !(publicSurface ["new", "trait"] associatedReferences clientImpls).contains "hidden-property"
#guard !(publicSurface ["new"] associatedReferences clientImpls).contains "associated-type"

def cLayout : List SignatureRef := [⟨"echo", "record"⟩, ⟨"record", "private-field-type"⟩]
def cCrate (decl : String) : String :=
  if decl == "echo" then "tool" else if decl == "record" then "codec" else "storage"
#guard foreignExposure ["echo"] cLayout cCrate (fun _ dst => dst != "storage") "tool" ==
  ["private-field-type"]
#guard foreignExposure [] cLayout cCrate (fun _ dst => dst != "storage") "tool" == []
#guard foreignExposure ["echo"] cLayout cCrate (fun _ _ => true) "tool" == []


#guard qualifiedReceiverMatches .shr (some .shr)
#guard qualifiedReceiverMatches .mut (some .mut)
#guard qualifiedReceiverMatches .val none
#guard !(qualifiedReceiverMatches .shr none)
#guard !(qualifiedReceiverMatches .mut (some .shr))

def traitMethod : MethodCandidate := ⟨"extension", some "T", true⟩
def inherentMethod : MethodCandidate := ⟨"inherent", none, true⟩

#guard selectMethods [] [] [traitMethod] == []
#guard selectMethods ["T"] [] [traitMethod] == [traitMethod]
#guard selectMethods [] ["T"] [traitMethod] == [traitMethod]
#guard selectMethods ["T"] [] [traitMethod, inherentMethod] == [inherentMethod]
#guard selectMethods ["T"] [] [traitMethod, {inherentMethod with accessible := false}] == [traitMethod]

#guard lookupLexical [[], ["inner", "inner"], ["outer"]] == ["inner"]
#guard lookupLexical [["first", "second"], ["outer"]] == ["first", "second"]
#guard lookupLexical [[], ["outer"]] == ["outer"]

#guard importRoot false (some "child") (some "dependency") == some "child"
#guard importRoot true (some "child") (some "dependency") == some "dependency"
#guard importRoot true (some "child") none == none

#guard flattenImports [] (.group ["crate", "a"]
  [.leaf .selfName (some "alias"), .group ["b"] [.leaf (.name ["Y"]) (some "Z")],
    .leaf (.name ["T"]) (some "_"), .leaf (.glob ["b"])]) ==
  [⟨["crate", "a"], some "alias", true⟩,
   ⟨["crate", "a", "b", "Y"], some "Z", false⟩,
   ⟨["crate", "a", "T"], some "_", false⟩]
#guard hasGlob (.group ["crate"] [.leaf (.name ["a"]), .group ["b"] [.leaf (.glob [])]])
#guard !hasGlob (.group ["crate"] [.leaf (.name ["a"]), .leaf .selfName])

-- RFC 0050 U1
#guard unusedImports
  [⟨"root", "f", ["f"], false⟩, ⟨"root", "_", ["U"], false⟩, ⟨"root", "g", ["g"], true⟩,
   ⟨"probe", "h", ["f"], false⟩]
  [⟨"root", some "f", "f"⟩, ⟨"root", none, "U"⟩] == ["h"]
#guard unusedImports [⟨"root", "f", ["f"], false⟩] [⟨"probe", some "f", "f"⟩] == ["f"]
#guard unusedImports [⟨"root", "T", ["T"], false⟩] [⟨"root", none, "T"⟩] == []

def x : Binding := ⟨a, "x", .value, "real-x", .everywhere⟩
def hidden : Binding := ⟨a, "hidden", .value, "hidden", .within a⟩

#guard lookupAt a child "hidden" .value [hidden] == ["hidden"]
#guard lookupAt a b "hidden" .value [hidden] == []
#guard lookupAt a foreignCrate "hidden" .value [hidden] == []

#guard (namedReexport child "exposed" .everywhere hidden).isNone
#guard (namedReexport b "renamed" .everywhere x).map (·.identity) == some "real-x"
def anonymousLocal : Binding := ⟨app, "_", .type, "local-trait", .everywhere⟩
def anonymousForwarded : Binding := ⟨b, "_", .type, "foreign-trait", .everywhere⟩
def anonymousValue : Binding := ⟨b, "_", .value, "hidden-value", .everywhere⟩
#guard exportedBindings app ["local-trait"]
  [anonymousLocal, anonymousForwarded, anonymousValue] == ["local-trait"]
#guard exportedBindings b ["foreign-trait"]
  [anonymousLocal, anonymousForwarded, anonymousValue] == ["foreign-trait"]
#guard chooseFile false [] [] "x" none [] [] [] matches .ok none
#guard chooseFile true [] [] "x" none [["x.prvb"], ["x", "mod.prvb"]] [] []
  matches .error .ambiguous
#guard chooseFile true ["src"] ["src"] "x" (some ["..", "nested", "x.prvb"])
    [["nested", "x.prvb"]] [["nested"]] [] matches .error .packageBoundary
#guard chooseFile true [] [] "x" none [["x.prvb"]] [] [["x.prvb"]] matches .error .cycle
#guard chooseFile true ["src"] ["src", "m"] "x" (some ["x.prvb"])
    [["src", "x.prvb"], ["src", "m", "x.prvb"]] [] [] matches .ok (some ["src", "x.prvb"])

def optJson : Declaration := {
  request := {key := "json", instanceId := "json@1", kind := .normal}
  optional := true
}
def devJson : Declaration := {request := {key := "json", instanceId := "json@1", kind := .development}}
def features : List Feature :=
  [⟨"default", [.local "fast"]⟩, ⟨"enable", [.dep "json"]⟩, ⟨"fast", [.forward "json" "simd" false]⟩,
   ⟨"diagnostics", [.forward "json" "logs" true]⟩]

#guard activateFeatures ⟨.normal, false⟩ [optJson] features ["diagnostics"] false
  matches .ok ⟨["diagnostics"], [], _⟩
#guard (activateFeatures ⟨.normal, false⟩ [optJson] features ["diagnostics", "enable"] false).toOption.map
  (fun p => p.requests.map (·.features)) == some [["logs"]]
#guard (activateFeatures ⟨.normal, true⟩ [optJson, devJson] features ["diagnostics"] false).toOption.map
  (fun p => p.requests.map (fun r => (r.kind, r.features))) == some [(.development, ["logs"])]
#guard (activateFeatures ⟨.normal, false⟩ [optJson] features [] true).toOption.map
  (fun p => (p.enabled, p.requests.map (·.features))) == some (["default", "fast"], [["simd"]])
#guard activateFeatures ⟨.normal, false⟩ [{optJson with platform := false}] features ["fast"] false
  matches .ok ⟨["fast"], [], _⟩
#guard activateFeatures ⟨.normal, false⟩ [optJson] features ["json"] false
  matches .error (.unknownFeature "json")
#guard (activateFeatures ⟨.normal, false⟩ [optJson] [⟨"fast", [.forward "json" "simd" false]⟩]
    ["fast"] false).toOption.map (·.enabled) == some ["fast", "json"]
#guard (activateFeatures ⟨.normal, false⟩ [optJson] [] ["json"] false).toOption.map
    (·.requests.length) == some 1
#guard activateFeatures ⟨.normal, false⟩ [optJson] [⟨"json", [.forward "json" "logs" true]⟩]
  ["json"] false matches .ok ⟨["json"], [], _⟩
#guard featureCatalogue [optJson] [⟨"json", []⟩] matches .error (.missingActivation "json")
#guard featureCatalogue [devJson] [⟨"bad", [.forward "json" "logs" true]⟩]
  matches .error (.expectedOptional "json")
#guard featureCatalogue [] [⟨"bad", [.local "bad"]⟩] matches .error (.directCycle "bad")

def targetJson : FeatureContextKey := ⟨"json@1", "linux", .target⟩
def selectedRoots : List RootFeatures := [⟨"a", ["shared", "fast"]⟩, ⟨"b", ["shared"]⟩]
#guard routeRootFeature selectedRoots (.bare "shared") == some [("a", "shared"), ("b", "shared")]
#guard routeRootFeature selectedRoots (.bare "fast") == some [("a", "fast")]
#guard routeRootFeature selectedRoots (.qualified "b" "shared") == some [("b", "shared")]
#guard routeRootFeature selectedRoots (.qualified "b" "fast") == none
#guard routeRootFeature selectedRoots (.qualified "c" "shared") == none
#guard routeRootFeature selectedRoots (.bare "absent") == none
#guard routeRootFeature (⟨"b", []⟩ :: selectedRoots) (.qualified "b" "shared") == none

def hostJson : FeatureContextKey := {targetJson with role := .host}
def windowsJson : FeatureContextKey := {targetJson with invocationTarget := "windows"}
def featureDemands : List FeatureDemand :=
  [⟨targetJson, ["simd"], false⟩, ⟨hostJson, ["build"], false⟩,
   ⟨targetJson, ["logs"], true⟩, ⟨windowsJson, ["win"], false⟩]

#guard uniteFeatureDemands targetJson featureDemands == (["simd", "logs"], true)
#guard uniteFeatureDemands hostJson featureDemands == (["build"], false)
#guard uniteFeatureDemands windowsJson featureDemands == (["win"], false)

def optionalDemands : List FeatureDemand :=
  [⟨targetJson, ["diagnostics"], false⟩, ⟨targetJson, ["enable"], false⟩]

#guard (let (names, defaults) := uniteFeatureDemands targetJson optionalDemands
  (activateFeatures ⟨.normal, false⟩ [optJson] features names defaults).toOption.map
    (fun p => p.requests.map (·.features))) == some [["logs"]]
#guard (activateFeatures ⟨.normal, false⟩ [{optJson with crateSelected := false}]
    features ["fast", "diagnostics"] false).toOption.map
    (fun p => (p.enabled, p.requests)) == some (["fast", "diagnostics"], [])

#guard (resolutionRequests true [{optJson with platform := false, crateSelected := false}, devJson]
    features [] false).toOption.map (·.map (fun r => (r.kind, r.features))) ==
      some [(.normal, ["simd", "logs"]), (.development, ["simd", "logs"])]
#guard (resolutionRequests false [{optJson with platform := false}, devJson]
    features ["fast"] false).toOption.map (·.map (fun r => (r.kind, r.features))) ==
      some [(.normal, ["simd"])]
#guard resolutionRequests false [optJson, devJson] features ["diagnostics"] false matches .ok []
#guard (activateFeatures ⟨.normal, false⟩ [optJson] features ["diagnostics"] false).toOption.any
  (fun p => !p.causes.any (fun c => match c with | .forwarded .. => true | _ => false))
#guard (activateFeatures ⟨.normal, false⟩ [optJson] features ["fast", "diagnostics"] false).toOption.any
  (fun p => p.causes.contains (.forwarded "diagnostics" "json" "logs"))


def codec : Request := {
  key := "codec"
  instanceId := "codec@1"
  kind := .normal
  features := ["base"]
  defaults := false
}
def platformCodec : Request := {codec with features := ["simd"], isPublic := true}
def devCodec : Request := {codec with kind := .development, features := ["mock"], isPublic := true}

#guard
  (project ⟨.normal, false⟩ [⟨codec, true, true, false, false⟩,
    ⟨platformCodec, false, true, false, false⟩]).toOption.map (·.map (·.isPublic)) == some [false]
#guard
  (project ⟨.normal, false⟩ [⟨codec, true, true, false, false⟩,
    ⟨platformCodec, true, true, true, false⟩]).toOption.map (·.map (·.features)) == some [["base"]]
#guard
  (project ⟨.normal, false⟩ [⟨codec, true, true, false, false⟩,
    ⟨platformCodec, true, true, true, true⟩]).toOption.map (·.map (·.features))
      == some [["base", "simd"]]
#guard
  (project ⟨.normal, true⟩ [⟨codec, true, true, false, false⟩,
    ⟨devCodec, true, true, false, false⟩]).toOption.map (·.map (·.isPublic)) == some [false]
#guard
  compose [codec, {codec with exact := [.flag "trace"]}] matches .error .conflictingExactCfg
#guard
  compose [codec, {codec with instanceId := "codec@2"}] matches .error .conflictingInstances
#guard
  (inherit (some {codec with exact := [.flag "one", .flag "two"]})
      ["simd"] none (some [.flag "two", .flag "one"]) .normal false).toOption.map
        (·.features) == some ["base", "simd"]
#guard inherit (some codec) [] none (some [.flag "trace"]) .normal false
  matches .error .conflictingExactCfg
#guard mergeTables [codec] [platformCodec] matches .error .duplicateSharedKey
#guard expandGroups [⟨"a", ["b"]⟩, ⟨"b", ["a", "c"]⟩, ⟨"c", []⟩] ["a"] == ["a", "b", "c"]
#guard publicClosure [⟨"app", "codec@1", true⟩, ⟨"codec@1", "wire", false⟩] "app"
  == ["app", "codec@1"]
#guard validateProviders [⟨"ssl", "one"⟩, ⟨"ssl", "two"⟩] matches .error .nativeConflict
#guard validateProviders [⟨"ssl", "one"⟩, ⟨"ssl", "one"⟩] matches .ok ()

#guard launchedTargets false [("unit", false), ("integration", true)] == ["unit"]
#guard launchedTargets true [("unit", false), ("integration", true)] == ["unit", "integration"]
#guard matchesTest ⟨"app", "lib", "app", ["unit", "filter"]⟩ false .ordinary (some "filter") false
#guard !(matchesTest ⟨"app", "lib", "app", ["unit", "filter"]⟩ false .ordinary (some "filter") true)

#guard selectTargets "foo-bar" {} [["src", "lib.prvb"], ["src", "main.prvb"]] [] matches
  .ok [⟨.library, "foo_bar", _⟩, ⟨.binary, "foo-bar", _⟩]
#guard selectTargets "app" {autolib := false} [["src", "lib.prvb"]] [] matches .ok []
#guard selectTargets "app" {} [["src", "bin", "tool.prvb"], ["src", "bin", "tool", "main.prvb"]] []
  matches .error .duplicateTarget
#guard selectTargets "app" {} [["src", "lib.prvb"], ["src", "alt.prvb"]]
  [⟨.library, "renamed", ["src", "alt.prvb"]⟩] matches .ok [⟨.library, "renamed", _⟩]
#guard workspaceMembers ["app"] [⟨"app", "a", true, false⟩, ⟨"a", "b", true, false⟩,
  ⟨"app", "excluded", true, true⟩, ⟨"app", "external", false, false⟩] == ["app", "a", "b"]
#guard defaultMembers ["a", "b"] none none matches .ok ["a", "b"]
#guard defaultMembers ["a", "b"] (some "a") none matches .ok ["a"]
#guard defaultMembers ["a", "b"] none (some ["missing"]) matches .error .unknownMember
#guard metadataClosure ["root"] [⟨"root", "optional", false, false⟩,
  ⟨"optional", "required", true, true⟩, ⟨"optional", "dev", true, false⟩,
  ⟨"optional", "binary", false, true⟩] == ["root", "optional", "required"]
#guard checkUnifiedReleases [⟨"io", ⟨1, 0, 0⟩, "a", true⟩, ⟨"io", ⟨1, 1, 0⟩, "b", true⟩]
  matches .error .releaseConflict
#guard checkUnifiedReleases [⟨"io", ⟨1, 0, 0⟩, "a", true⟩, ⟨"io", ⟨1, 0, 0⟩, "b", false⟩]
  matches .ok ()

#guard releaseTag [] "1.2.3" == "v1.2.3"
#guard releaseTag ["components", "codec"] "1.2.3" == "components/codec/v1.2.3"
#guard selectReleaseTag ["codec"] "1.2.3"
  [("v1.2.3", "root-commit"), ("codec/v1.2.3", "codec-commit")] == some "codec-commit"
#guard selectReleaseTag ["codec"] "1.2.3" [("v1.2.3", "root-commit")] == none
#guard resolveTag "codec/v1.2.3" [("codec/v1.2.3", "annotated-tag")]
  [("codec/v1.2.3", "commit")] == some "commit"
#guard resolveTag "codec/v1.2.3" [("codec/v1.2.3", "commit")] [] == some "commit"

private def normalEdge : LockedEdge := ⟨"app", "dependencies", "codec", "^1", "at-a"⟩
private def windowsEdge : LockedEdge := ⟨"app", "target.windows.dependencies", "win", "^2", "at-b"⟩
#guard lockCovers [normalEdge, windowsEdge] [normalEdge]
#guard !lockCovers [normalEdge] [normalEdge, windowsEdge]
#guard !lockCovers [normalEdge, windowsEdge] [normalEdge, { windowsEdge with request := "^1" }]
#guard !lockCovers [normalEdge, { normalEdge with selected := "at-b" }] [normalEdge]
#guard replaySource "good" (some "good") none true
#guard !replaySource "good" none (some "good") true
#guard !replaySource "good" (some "bad") (some "good") false
#guard replaySource "good" none (some "good") false
#guard patchEligible true "owner.dev/codec" "owner.dev/codec" true
#guard !patchEligible false "owner.dev/codec" "owner.dev/codec" true
#guard !patchEligible true "owner.dev/codec" "another.dev/codec" true
#guard !patchEligible true "owner.dev/codec" "owner.dev/codec" false
#guard !preferEqualVersionPatch "1.2.0" "1.2.0+fork"

end Reference.Organization.Checks
