import Reference.Validity.TargetLayout

/-! Type and layout judgments for the conservative extern examples.
These projections stop before function bodies or header publication. -/
namespace Reference.Validity.ForeignCases
open ForeignValue ForeignDeclaration RecordLayout

-- spec: trust.abi.values trust.abi.type trust.layout
def u32 : Ty := .scalar (.integer 32 true)

-- spec: trust.abi.values trust.abi.type trust.layout
def boolean : Ty := .scalar .boolean

-- spec: trust.abi.values trust.abi.type trust.layout
def qualified : Flags := ⟨true,true,true,true⟩

-- spec: trust.abi.type
def localPair : Ty := .record { qualified with external := false } [u32]

-- spec: trust.layout
def c : ForeignRecord.ABI where
  scalar
    | .boolean => ⟨1,1,by decide,fun _ => rfl⟩
    | .float true => ⟨8,8,by decide,by decide⟩
    | _ => ⟨4,4,by decide,by decide⟩
  positive s := by cases s with
    | float w => cases w <;> decide
    | _ => exact Nat.zero_lt_succ _

-- spec: trust.abi.values
theorem identity :
    signature ⟨[u32],u32⟩ = .ok .value := by
  simp [signature,u32,admit,classify]

-- spec: trust.abi.values trust.abi.type trust.layout mem.layout
theorem pair :
    let t := Ty.record qualified [u32,boolean]
    signature ⟨[t],u32⟩ = .ok .value ∧
    validate [⟨true,true,true,.record true true true [u32,boolean]⟩] =
      .ok [⟨true,true,true,.record true true true [u32,boolean]⟩] ∧
    ForeignRecord.lower c .parameter t = .ok ⟨[0,4],⟨8,4⟩⟩ := by
  intro t
  have ok : Permitted .parameter t .value :=
    .record (by simp) (by
      intro x mem
      rcases List.mem_cons.mp mem with h|h
      · subst x; exact .integer
      · rw [List.mem_singleton] at h; subst x; exact .boolean)
  refine ⟨(boundary ..).mpr ⟨?_,.integer⟩,?_,(ForeignRecord.lowered ..).mpr ⟨⟨_,ok⟩,?_⟩⟩
  · simpa
  · simp [validate,check,target,u32,boolean,classify]
  · simp only [t,ForeignRecord.plan,List.map,ForeignRecord.field,u32,boolean]
    rfl

-- spec: trust.abi.values
theorem borrow :
    signature ⟨[.excluded .borrowed],.unit⟩ = .error () := by simp [signature,classify]

-- spec: trust.abi.values trust.abi.type
theorem linear :
    validate [⟨true,false,false,.record true false false [u32]⟩] = .error () := by
  simp [validate,check,target,classify]

-- spec: trust.abi.values trust.abi.type types.zero-size
theorem logical :
    admit .field (.record qualified [u32,.excluded .logical]) = .error () :=
  nested _ _ _ _ (by simp) (forbidden _ .logical)

-- spec: trust.abi.type
theorem private_nested :
    let ds : List Declaration :=
      [⟨true,false,false,.record true true true [u32]⟩,
       ⟨true,true,false,.record true true true [.record qualified [u32]]⟩]
    validate ds = .ok ds := by
  simp [validate,check,target,u32,qualified,classify]

-- spec: trust.abi.type
theorem alias_rejected :
    validate [⟨true,false,false,.alias localPair⟩] = .error () := by
  simp [validate,check,target,localPair,classify]

-- spec: trust.abi.type
theorem enumeration :
    validate [⟨true,true,false,.enumeration⟩] = .error () := by simp [validate,check,target,classify]

-- spec: trust.abi.type
theorem union :
    validate [⟨true,false,false,.union⟩] = .error () := by simp [validate,check,target,classify]

-- spec: trust.abi.type
theorem inner :
    validate [⟨true,false,false,.record true true true [localPair]⟩] = .error () := by
  simp [validate,check,target,localPair,classify]

-- spec: trust.abi.type
theorem ordinary :
    signature ⟨[localPair],localPair⟩ = .error () := by simp [signature,localPair,classify]

-- spec: trust.layout mem.layout mach.value.size
theorem padding :
    let b := c.scalar .boolean
    let w := c.scalar (.integer 32 true)
    pack [b,w,b] = ⟨[0,4,8],⟨12,4⟩⟩ := rfl

end Reference.Validity.ForeignCases
