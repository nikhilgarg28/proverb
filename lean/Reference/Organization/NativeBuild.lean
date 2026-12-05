/-! Pinned toolchain selection and native provider identity. -/
namespace Reference.Organization

structure ToolchainRecord where
  target : String
  backend : String
  compiler : String
  image : String
  deriving BEq, Repr

def selectToolchain (records : List (String × ToolchainRecord)) (name target backend compiler : String) :
    Option ToolchainRecord := do
  let record ← records.lookup name
  if record.target == target && record.backend == backend && record.compiler == compiler then
    some record
  else
    none

def oneProviderPerIdentity (providers : List (String × String)) : Bool :=
  providers.all (fun (identity, provider) =>
    providers.all (fun (otherIdentity, otherProvider) =>
      identity != otherIdentity || provider == otherProvider))

end Reference.Organization
