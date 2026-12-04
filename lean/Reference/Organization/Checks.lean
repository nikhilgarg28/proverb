import Reference.Organization.Packages

namespace Reference.Organization.Checks
open Reference.Organization

def normal : Configuration := ⟨[.flag "test", .flag "unix", .value "feature" "fast"], [.flag "unix"]⟩
def testing : Configuration := { normal with enabled := .flag "test" :: normal.enabled }

#guard evaluate normal (.all []) matches .ok true
#guard evaluate normal (.any []) matches .ok false
#guard evaluate normal (.any [.literal true, .atom (.flag "typo")]) matches .error (.unknown _)
#guard evaluate normal (.atom (.value "feature" "typo")) matches .error (.unknown _)
#guard selectAttributes normal .field [.cfgAttr (.literal true) [.cfg (.literal false)]]
  matches .ok ⟨_, false⟩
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
#guard selectForm normal true (.form .function "hidden" [.test] {} []) matches .ok none
#guard selectForm testing true (.form .function "registered" [.test] {terminates := true} [])
  matches .ok (some (.form _ _ _ true []))
#guard selectForm testing true (.form .localFunction "lost" [.test] {terminates := true} [])
  matches .error .invalidTest
#guard selectForm testing true (.form .function "takesArgs" [.test]
    {ordinaryParameters := 1, terminates := true} []) matches .error .invalidTest
#guard selectForm testing true (.form .function "wrongReturn" [.test] {} [])
  matches .error .invalidTest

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

def x : Binding := ⟨a, "x", .value, "real-x", .everywhere⟩
def hidden : Binding := ⟨a, "hidden", .value, "hidden", .within a⟩
def globs : List Glob := [⟨a, b, .everywhere⟩, ⟨b, a, .everywhere⟩, ⟨b, app, .everywhere⟩]

#guard (namedReexport child "exposed" .everywhere hidden).isNone
#guard (namedReexport b "renamed" .everywhere x).map (·.identity) == some "real-x"
#guard lookup app "x" .value (globClosure [x, hidden] globs) == ["real-x"]
#guard lookup app "hidden" .value (globClosure [x, hidden] globs) == []
#guard lookup b "x" .value (globClosure [] globs) == []
#guard lookup app "x" .value (globClosure [x, { x with scope := app, identity := "override" }] globs)
  == ["override"]
#guard lookup b "x" .value (globClosure [x, { x with scope := app, identity := "other" }]
  (⟨app, b, .everywhere⟩ :: globs)) == ["other", "real-x"] ||
  lookup b "x" .value (globClosure [x, { x with scope := app, identity := "other" }]
  (⟨app, b, .everywhere⟩ :: globs)) == ["real-x", "other"]
#guard chooseFile false [] [] "x" none [] [] [] matches .ok none
#guard chooseFile true [] [] "x" none [["x.prvb"], ["x", "mod.prvb"]] [] []
  matches .error .ambiguous
#guard chooseFile true ["src"] ["src"] "x" (some ["..", "nested", "x.prvb"])
    [["nested", "x.prvb"]] [["nested"]] [] matches .error .packageBoundary
#guard chooseFile true [] [] "x" none [["x.prvb"]] [] [["x.prvb"]] matches .error .cycle
#guard chooseFile true ["src"] ["src", "m"] "x" (some ["x.prvb"])
    [["src", "x.prvb"], ["src", "m", "x.prvb"]] [] [] matches .ok (some ["src", "x.prvb"])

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

end Reference.Organization.Checks
