import Lean

/-! Check every named theorem and its dependencies with the six commands
shipped by the pinned Lean release. Run after the fresh kernel replay.
A negative result needs a specific diagnostic. An arbitrary failure,
such as a missing executable, cannot make the control pass. -/

open System

private def fail {α} (reason : String) : IO α := throw (IO.userError reason)

private def writeExport (bin path : FilePath) (args : Array String) : IO Unit := do
  let writer ← IO.FS.Handle.mk path .write
  let child ← IO.Process.spawn {
    cmd := (bin / "leanexport").toString, args
    env := #[("LEAN_ABORT_ON_PANIC", some "1")]
    stdout := .piped }
  repeat
    let bytes ← child.stdout.read (1024*1024)
    if bytes.isEmpty then break
    writer.write bytes
  writer.flush
  unless (← child.wait) == 0 do fail s!"export failed for {path}"

private def prepare (bin dir : FilePath) : IO Unit := do
  let roots := (← IO.FS.readFile "claims/theorems").trimAsciiEnd.toString.splitOn "\n"
  writeExport bin (dir / "proof.ndjson")
    (#["Result","--","Quot","Quot.mk","Quot.lift","Quot.ind"] ++ roots.toArray)
  writeExport bin (dir / "id.ndjson") #["Init","--","id_eq"]
  -- In this pinned export 63 denotes the proposition and 68 denotes its proof.
  let good ← IO.FS.readFile (dir / "id.ndjson")
  let bad := good.replace "\"type\":63,\"value\":68" "\"type\":63,\"value\":63"
  unless bad != good do fail "the control export has changed"
  IO.FS.writeFile (dir / "invalid.ndjson") bad
  let pin := (← IO.Process.getCurrentDir) / "claims/export.sha256"
  let check ← IO.Process.output {
    cmd := "shasum", args := #["-a","256","-c","--quiet", pin.toString], cwd := some dir }
  unless check.exitCode == 0 && check.stderr.isEmpty && check.stdout.isEmpty do
    fail s!"export digest mismatch\n{check.stdout}{check.stderr}"

private def target (dir : FilePath) (checker file : String) : IO String := do
  let path := (dir / file).toString
  if checker != "nanoda_bin" then return path
  let config := dir / "nanoda.json"
  IO.FS.writeFile config (Lean.Json.mkObj [
    ("export_file_path", path), ("use_stdin", false),
    ("permitted_axioms", Lean.toJson ["propext","Quot.sound"]),
    ("unpermitted_axiom_hard_error", true), ("num_threads", 4),
    ("nat_extension", true), ("string_extension", true)]).compress
  return config.toString

private def tools : List (String × Array String) := [
  ("leanchecker", #["--from-export"]),
  ("leanchecker-paranoid", #["--from-export"]),
  ("lean4lean", #["--import"]),
  ("nanoda_bin", #[]),
  ("con-leche", #[]),
  ("con-ron", #[])]

private def check (bin dir : FilePath) (checker : String) (flags : Array String)
    (file : String) : IO Unit := do
  let negative := file == "invalid.ndjson"
  let arg ← target dir checker file
  let child ← IO.Process.output {
    cmd := (bin / checker).toString, args := flags.push arg
    env := #[("LEAN_ABORT_ON_PANIC", if negative then none else some "1"),
      ("RUST_BACKTRACE", some "0")] }
  let out := child.stdout ++ child.stderr
  if negative then
    let diagnostic := if checker == "nanoda_bin" then
        out.contains "assertion failed: self.def_eq(u, v)"
      else out.contains "type mismatch" && out.contains "id_eq"
    unless child.exitCode != 0 && diagnostic do
      fail s!"{checker} failed the negative control\n{out}"
  else
    unless child.exitCode == 0 && !out.contains "PANIC" && !out.contains "panicked" do
      fail s!"{checker} failed on {file}\n{out}"

def main (args : List String) : IO Unit := do
  let [dest] := args | fail "usage: lean --run tools/Kernels.lean OUTPUT_DIR"
  let dir := FilePath.mk dest
  IO.FS.createDirAll dir
  let bin := (← Lean.findSysroot) / "bin"
  prepare bin dir
  for (name,flags) in tools do
    for file in ["id.ndjson","invalid.ndjson","proof.ndjson"] do
      check bin dir name flags file
    IO.println s!"PASS {name} on the proof export and both controls"
    (← IO.getStdout).flush
