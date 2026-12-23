import Std

/-! Read a checked statement and its assumptions without importing its code.
Dependencies stop at the boundary of Init. The axiom sets in the census
include transitive uses through Init. -/

open System

private def fail {α} (reason : String) : IO α := throw (IO.userError reason)

private def rows (file : FilePath) (sep : String := "\n") : IO (List String) := do
  return (← IO.FS.readFile file).trimAsciiEnd.toString.splitOn sep

private def reports : IO FilePath := do
  let pin := (← IO.Process.getCurrentDir) / "claims/reference.sha256"
  for variant in ["native","model","lean"] do
    let dir := FilePath.mk "build" / variant
    if ← dir.isDir then
      let out ← IO.Process.output {
        cmd := "shasum", args := #["-a","256","-c","--quiet",pin.toString], cwd := some dir }
      if out.exitCode == 0 && out.stderr.isEmpty && out.stdout.isEmpty then return dir
  fail "no matching proof reports. Run lean --run Replay.lean first"

private abbrev Graph := Std.HashMap String (List String)
private abbrev Index := Std.HashMap String (String × String)

private def explain (base : FilePath) (decls : Index) (root : String) : IO Unit := do
  let mut graph : Graph := {}
  let mut external : Std.HashMap String String := {}
  for row in ← rows (base / "dependencies.tsv") do
    let [src,owner,dep] := row.splitOn "\t" | fail "bad dependency row"
    graph := graph.insert src (dep :: graph.getD src [])
    if !(decls.contains dep) then external := external.insert dep owner
  let mut visit := [root]
  let mut closure : Std.HashSet String := {}
  repeat
    let n :: rest := visit | break
    visit := rest
    if closure.contains n then continue
    closure := closure.insert n
    visit := graph.getD n [] ++ visit
  IO.println "declaration\tfile_or_import\ttransitive_axioms"
  for n in closure.toArray.qsort (· < ·) do
    if let some (file,ax) := decls[n]? then IO.println s!"{n}\t{file}\t{ax}"
    else IO.println s!"{n}\t{external[n]!}\tsee root"

private def inspect (base : FilePath) (key : String) (deps : Bool) : IO Unit := do
  let mut names := [key]
  for row in (← rows "claims/claims.tsv").drop 1 do
    let [id,n,statement,premises,limit,control] := row.splitOn "\t" | fail "bad claim"
    if key == id then
      if !deps then IO.println s!"{statement}\n{premises}\n{limit}\n"
      names := if deps then [n] else [n,control]
      break
  let mut decls : Index := {}
  for row in ← rows (base / "declarations.tsv") do
    let [file,_,_,_,n,ax] := row.splitOn "\t" | fail "bad declaration row"
    decls := decls.insert n (file,ax)
  let statements ← rows (base / "statements.txt") "\n\n"
  for name in names do
    let some (src,ax) := decls[name]? | fail s!"unknown claim or name {name}"
    if deps then
      explain base decls name
    else
      let some block := statements.find? (·.startsWith (src ++ "\n" ++ name ++ "\n"))
        | fail s!"{name} is not a named theorem. See claims/theorems"
      if name != names.head! then IO.println "Paired control"
      IO.println s!"{block}\nTransitive axioms  {ax}\n"

def main (args : List String) : IO Unit := do
  match args with
  | [key] => inspect (← reports) key false
  | [key,"--deps"] => inspect (← reports) key true
  | _ => fail "lean --run tools/Read.lean CLAIM_OR_THEOREM [--deps]"
