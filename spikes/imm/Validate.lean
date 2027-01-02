import LLVM
open IMM Demo LLVM

/- External checks driven by Lean. GenMC has its own harness ABI. No output
   from these tools can discharge an obligation in the proof files. -/
namespace Check

def header := "target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_thread_create(ptr,ptr,ptr)
declare ptr @__VERIFIER_thread_join(i64)
declare void @__VERIFIER_assert_fail(ptr,ptr,i32)
@msg = private constant [6 x i8] c\"query\\00\"
@slot0 = global i32 0, align 4
@slot1 = global i32 0, align 4
"

def globals (n : Nat) := String.join ((List.range n).map fun i =>
  s!"@x{i} = global i32 0, align 4\n")

def harness (count : Nat) (query : String) :=
  let ids := (List.range count).map (·+1)
  "define i32 @main() {\n" ++
  String.join (ids.map fun i =>
    s!"%id{i} = call i32 @__VERIFIER_thread_create(ptr null, ptr @worker{i}, ptr null)\n") ++
  String.join (ids.map fun i =>
    s!"%t{i} = sext i32 %id{i} to i64\ncall ptr @__VERIFIER_thread_join(i64 %t{i})\n") ++
  "%m = load i32, ptr @slot0, align 4\n%n = load i32, ptr @slot1, align 4\n" ++ query ++
  "\nbr i1 %bad, label %found, label %done
found:
call void @__VERIFIER_assert_fail(ptr @msg, ptr @msg, i32 1)
unreachable
done:
ret i32 0
}
"

def depThread (id src dst : Nat) (ord : String) :=
  s!"define ptr @worker{id}(ptr %unused) " ++ "{\n" ++
  s!"%v = load atomic i32, ptr @x{src} {ord}, align 4\n" ++
  "%k = or i32 %v, 1\n%y = and i32 %k, 1\n" ++
  s!"store atomic i32 %y, ptr @x{dst} {ord}, align 4\n" ++
  s!"store i32 %v, ptr @slot{src}, align 4\n" ++ "ret ptr null\n}\n"

def dependency (ord : String) :=
  header ++ globals 2 ++ depThread 1 0 1 ord ++ depThread 2 1 0 ord ++
  harness 2 "%l = icmp eq i32 %m, 1\n%r = icmp eq i32 %n, 1\n%bad = and i1 %l, %r"

-- Each carrier has its own straight-line projection from the proved program.
-- An unavailable signal exits the carrier early. Only the successful path
-- sets slot1. The program-order list includes arbitrary gaps between events.
def carrier (id : Nat) (v : UInt32) : String := Id.run do
  let mut s := s!"define ptr @worker{id}(ptr %unused) " ++ "{\n"
  for e in live do
    if e.tid != id then continue
    let op := instructions v e
    let i := e.idx
    s := s ++ render op i ++ "\n"
    match op with
    | .load 0 => s := s ++ s!"store i32 %v{i}, ptr @slot0, align 4\n"
    | .load _ =>
      s := s ++ s!"%ok{i} = icmp eq i32 %v{i}, 1\nbr i1 %ok{i}, label %go{i}, label %stop\ngo{i}:\n"
      if e == exitRecv then s := s ++ "store i32 1, ptr @slot1, align 4\n"
    | _ => pure ()
  return s ++ "br label %stop\nstop:\nret ptr null\n}\n"

def job (v : UInt32) (positive : Bool) :=
  header ++ globals 6 ++ String.join ([1,2,3,4].map (carrier · v)) ++
  harness 4 (s!"%doneflag = icmp eq i32 %n, 1\n%wrong = icmp {if positive then "eq" else "ne"} i32 %m, {v}\n"
    ++ "%bad = and i1 %doneflag, %wrong")

def primitives :=
  globals 1 ++ "define void @operations() {\n" ++
  String.join (([Inst.store 0 7,.load 0,.exchange 0 4,.cas 0 4 5,.fence]).zipIdx.map fun (i,n) =>
    render i n ++ "\n") ++ "ret void\n}\n"

def exec (cmd : String) (args : Array String) : IO String := do
  let r ← IO.Process.output {cmd,args}
  if r.exitCode != 0 then throw (IO.userError s!"{cmd} {args} failed {r.stderr} {r.stdout}")
  return r.stdout

def probe (path : String) (expect : Bool) : IO Unit := do
  let r ← IO.Process.output {cmd := "genmc",args :=
    #["--imm","--disable-mm-detector","--disable-estimation",path]}
  let log := r.stdout ++ r.stderr
  IO.FS.writeFile (path ++ ".log") log
  let found := r.exitCode == 42 && log.contains "Assertion violation: query"
  let safe := r.exitCode == 0 && log.contains "No errors were detected"
  unless (if expect then found else safe) do
    throw (IO.userError s!"{path} unexpected GenMC result {log}")

def check (dir name ir : String) (outcomes : Option (Bool × Bool)) : IO Unit := do
  let file := dir ++ "/" ++ name
  let raw := file ++ ".ll"
  let opt := file ++ ".opt.ll"
  IO.FS.writeFile raw ir
  let _ ← exec "opt" #["-passes=default<O2>","-verify-each","-S",raw,"-o",opt]
  for target in ["aarch64","x86_64"] do
    let _ ← exec "llc" #["-O2","-mtriple=" ++ target ++ "-linux-gnu",opt,
      "-o",file ++ "." ++ target ++ ".s"]
  if let some (pre,post) := outcomes then
    probe raw pre
    probe opt post
    IO.println s!"{name}: GenMC IMM query reachable raw={pre}, O2={post}"
  if name == "dependent" then
    let folded ← IO.FS.readFile opt
    unless folded.contains "store atomic i32 1, ptr @x1 monotonic" &&
        folded.contains "store atomic i32 1, ptr @x0 monotonic" do
      throw (IO.userError "optimizer did not fold both dependencies")

def test (d : String) : IO Unit := do
  IO.FS.createDirAll d
  for cmd in ["opt","llc","genmc"] do
    IO.println ((← exec cmd #["--version"]).splitOn "\n" |>.take 3)
  check d "dependent" (dependency "monotonic") (some (false,true))
  check d "protected" (dependency "seq_cst") (some (false,false))
  check d "primitives" primitives none
  for n in ([0,1,42,2147483648,4294967295] : List UInt32) do
    check d s!"bad-{n}" (job n false) (some (false,false))
    check d s!"complete-{n}" (job n true) (some (true,true))
  let mutant := (job 42 false).replace "store atomic i32 42," "store atomic i32 43,"
  check d "wrong-payload" mutant (some (true,true))
  IO.println "LLVM verification, cross-compilation and expected GenMC outcomes passed."
end Check
def main (args : List String) := Check.test (args.headD "/tmp/imm-validation")
