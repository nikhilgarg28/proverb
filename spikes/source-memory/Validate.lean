import Std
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

def increment (fused : Bool) :=
  let body := if fused then "%v = atomicrmw add ptr @x0, i32 1 seq_cst, align 4\n"
    else "%v = load atomic i32, ptr @x0 seq_cst, align 4\n" ++
      "%n = add i32 %v, 1\nstore atomic i32 %n, ptr @x0 seq_cst, align 4\n"
  let worker := fun (i : Nat) =>
    s!"define ptr @worker{i+1}(ptr %unused) " ++ "{\n" ++ body ++
    s!"store i32 %v, ptr @slot{i}, align 4\n" ++ "ret ptr null\n}\n"
  header ++ globals 1 ++ worker 0 ++ worker 1 ++
    harness 2 "%l = icmp eq i32 %m, 0\n%r = icmp eq i32 %n, 0\n%bad = and i1 %l, %r"

def test (d : String) : IO Unit := do
  IO.FS.createDirAll d
  for cmd in ["opt","llc","genmc"] do
    IO.println ((← exec cmd #["--version"]).splitOn "\n" |>.take 3)
  check d "dependent" (dependency "monotonic") (some (false,true))
  check d "protected" (dependency "seq_cst") (some (false,false))
  let copy := (dependency "monotonic").replace "store atomic i32 %y," "store atomic i32 %v,"
  check d "copy" copy (some (false,false))
  check d "lost" (increment false) (some (true,true))
  check d "fused" (increment true) (some (false,false))
end Check

def main (args : List String) := Check.test (args.headD "/tmp/source-validation")
