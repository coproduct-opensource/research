import Lean

/-! Offline replay. Run in the directory containing lean-toolchain.
The development cache is optional. A cold run builds in an empty directory. -/

open System
namespace Replay

abbrev Env := Array (String × Option String)
abbrev Keys := Std.HashSet String
abbrev Map (α : Type) := Std.HashMap String α

def fail {α} (reason : String) : IO α := throw (IO.userError reason)

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def lines (s : String) := s.trimAsciiEnd.toString.splitOn "\n"

def read (p : FilePath) := IO.FS.readFile p

def run (cmd : String) (args : Array String) (env : Env := #[])
    (cwd : Option FilePath := none) : IO String := do
  let child ← IO.Process.output { cmd, args, cwd, env := env.push ("LC_ALL",some "C") }
  let result := child.stdout ++ child.stderr
  if child.exitCode != 0 then
    fail s!"{cmd} {String.intercalate " " args.toList}\n{result}"
  return result.trimAsciiEnd.toString

def ensure (actual expected : String) : IO Unit := do
  unless actual.contains expected do fail s!"expected {expected}\n{actual}"

def digest (s : String) :=
  s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def hashes (files : List String) : IO (Map String) := do
  if files.isEmpty then return {}
  let rows := lines (← run "shasum" (#["-a","256"] ++ files.toArray))
  unless rows.length == files.length do fail "missing SHA-256 digest"
  let mut m := {}
  for file in files, row in rows do
    let d := (row.take 64).toString
    unless digest d && row == d ++ "  " ++ file do fail s!"unexpected checksum output {row}"
    m := (m : Map String).insert file d
  return m

/-- Only the root cache and the inventory itself may be left out. -/
partial def entries (dir : FilePath := ".") : IO (Array String) := do
  let mut paths := #[]
  for e in ← dir.readDir do
    let name := e.fileName
    let path := if dir == "." then FilePath.mk name else dir / name
    let kind := (← path.symlinkMetadata).type
    unless name.toList.all (fun c => c.isAlphanum || ".-_".toList.contains c) &&
        !(name.startsWith "-") do fail s!"unexpected filename: {path}"
    if path == "build" then
      unless kind == .dir do fail "build must be a directory"
    else if path == "SHA256SUMS" then
      unless kind == .file do fail "SHA256SUMS must be a regular file"
    else if kind == .dir then
      paths := paths ++ (← entries path)
    else if kind == .file then
      paths := paths.push path.toString
    else fail s!"unexpected file type: {path}"
  return paths

def inventory : IO String := do
  let files := ((← entries ".").qsort (· < ·)).toList
  let values ← hashes files
  let rows := files.map fun p => s!"{values[p]!}  {p}"
  return String.intercalate "\n" rows ++ "\n"

def verifyTree (expected : String) : IO Unit := do
  let actual ← inventory
  if actual != expected then
    for a in lines actual, b in lines expected do
      if a != b then fail s!"different source inventory\nrecorded: {b}\nfound:    {a}"
    fail "incomplete or extended source inventory"
  unless expected == (← read "SHA256SUMS") do fail "source inventory changed during replay"

def sums (where_ : FilePath) (paths : Array String) : IO Unit := do
  let out ← run "shasum" (#["-a","256","-c","--quiet"] ++ paths) #[] (some where_)
  unless out.isEmpty do fail out

structure Tools where
  lean : String
  checker : String
  native : Bool

def tools (rust : Bool) : IO Tools := do
  let pinned := (← read "lean-toolchain").trimAscii.toString
  unless pinned == "leanprover/lean4:v" ++ Lean.versionString do
    fail s!"run with {pinned}"
  let bin := (← Lean.findSysroot) / "bin"
  let lean := (bin / "lean").toString
  let version ← run lean #["--version"]
  ensure version Lean.githash
  ensure version "6be762c4573d467cf3159beda61a8e74cc269a36"
  say version
  let mut native := false
  if rust then
    let [_,channel,_] := lines (← read "rust-toolchain.toml") | fail "unexpected Rust pin"
    let compiler ← run "rustc" #["-Vv"]
    let some release := (lines compiler).find? (·.startsWith "release: ") | fail "no Rust version"
    let number := (release.drop 9).toString
    unless channel == s!"channel = \"{number}\"" do fail s!"expected Rust {channel}"
    ensure compiler "commit-hash: 20ddd01716a87c0fcf06ae4752d85a4abc15bcdf"
    ensure (← run "cargo" #["--version"]) s!"cargo {number} "
    native := (lines compiler).contains "host: aarch64-apple-darwin"
    say s!"rustc and Cargo {number}"
  return ⟨lean,(bin / "leanchecker").toString,native⟩

structure Source where
  name : String
  path : String
  root : String
  deps : List String

def moduleSource (path : String) : IO Source := do
  let p := FilePath.mk path
  let some name := p.fileStem | fail s!"bad path {path}"
  let root := (p.parent.getD ".").toString
  unless ["universal","interaction","."].contains root && name.toList.all Char.isAlphanum &&
    path == (if root == "." then "" else root ++ "/") ++ name ++ ".lean" do
    fail s!"unexpected path {path}"
  let (imports, _, messages) ← Lean.Elab.parseImports (← read p) (some path)
  unless messages.toList.isEmpty && !imports.isEmpty do fail s!"bad header in {path}"
  let deps := imports.toList.map (fun i => i.module.toString)
  return ⟨name,path,root,deps⟩

/-- List all and only modules reachable from Result.lean, in import order. -/
partial def order (sources : Map Source) (name : String)
    (visiting built : Keys) (acc : Array Source) : IO (Keys × Array Source) := do
  if name == "Init" || built.contains name then return (built,acc)
  if visiting.contains name then fail s!"cycle through {name}"
  let some src := sources[name]? | fail s!"missing source {name}"
  let mut result := (built,acc)
  for dep in src.deps do
    result ← order sources dep (visiting.insert name) result.1 result.2
  return (result.1.insert name,result.2.push src)

def project : IO (Array Source) := do
  let listed := lines (← read "claims/modules")
  let mut paths := #[]
  for dir in [FilePath.mk "universal","interaction"] do
    for e in ← dir.readDir do
      if e.fileName.endsWith ".lean" then paths := paths.push e.path.toString
  unless paths.qsort (· < ·) == listed.toArray do fail "module index differs from the source tree"
  let mut sources : Map Source := {}
  for path in listed ++ ["Result.lean"] do
    let src ← moduleSource path
    if sources.contains src.name then fail s!"duplicate source {src.name}"
    sources := sources.insert src.name src
  let (_,ordered) ← order sources "Result" {} {} #[]
  unless ordered.size == sources.size do fail "an indexed source is not in the proof"
  return ordered

def key := s!"{Lean.githash} {System.Platform.target} 1"

def object (dir : FilePath) (m : Source) := (dir / (m.name ++ ".olean")).toString

def cache (path : FilePath) (sources : Array Source) : IO (Map (String × String)) := do
  let log := path / "cache.tsv"
  unless ← log.pathExists do return {}
  let stamp :: rows := lines (← read log) | return {}
  unless stamp == key do return {}
  let mut entries : Map (String × String) := {}
  for row in rows do
    let [name,src,obj] := row.splitOn "\t" | return {}
    unless digest src && digest obj do return {}
    entries := entries.insert name (src,obj)
  let present ← (sources.toList.map (object path)).filterM (fun p => (FilePath.mk p).pathExists)
  let found ← hashes present
  for m in sources do
    if (entries[m.name]?.map Prod.snd) != found[object path m]? then entries := entries.erase m.name
  return entries

def compile (t : Tools) (path : FilePath) (reuse : Bool) : IO (Env × Keys × Nat) := do
  IO.FS.createDirAll path
  let env : Env := #[("LEAN_PATH",some path.toString)]
  let sources ← project
  let files ← hashes (sources.toList.map (·.path))
  let prior ← if reuse then cache path sources else pure {}
  let mut dirty : Keys := {}
  for m in sources do
    if (prior[m.name]?.map Prod.fst) == files[m.path]? && !m.deps.any dirty.contains then
      continue
    let text ← run t.lean #["--root=" ++ m.root,"-o",object path m,m.path] env
    unless text.isEmpty do fail s!"unexpected diagnostic in {m.path}\n{text}"
    dirty := dirty.insert m.name
  if reuse then
    let fresh ← hashes (sources.toList.map (object path))
    let rows := sources.toList.map fun s =>
      s!"{s.name}\t{files[s.path]!}\t{fresh[object path s]!}"
    IO.FS.writeFile (path / "cache.tsv") (String.intercalate "\n" (key::rows) ++ "\n")
  return (env,dirty,sources.size)

def build (t : Tools) (path : FilePath) (reuse : Bool) : IO Env := do
  let (env,dirty,count) ← compile t path reuse
  say s!"Built {dirty.size} of {count} modules including Result"
  let checked ← run t.checker #["--fresh","-v","Result"] env
  ensure checked "replaying Result with --fresh"
  say "PASS fresh kernel replay"
  return env

def index (theorems : Map String) (entries : List String) : IO String := do
  let header :: rs := entries | fail "missing claims"
  unless header == "id\ttheorem\tresult\tassumptions\tlimit\tcontrol" && !rs.isEmpty do
    fail "invalid claim header or no claims"
  let mut records := s!"source\tcontrol_source\t{header}\n"
  let mut used : Keys := {}
  for row in rs do
    let fields := row.splitOn "\t"
    let [id,name,_,_,_,control] := fields | fail s!"bad claim {row}"
    unless fields.all (fun s => !s.trimAscii.isEmpty) && !used.contains id && name != control do
      fail s!"incomplete, duplicate or circular record {id}"
    let some src := theorems[name]? | fail s!"unknown theorem {name}"
    let some other := theorems[control]? | fail s!"unknown control {control}"
    used := used.insert id
    records := records ++ s!"{src}\t{other}\t{row}\n"
  return records

def reject (action : IO α) : IO Unit := do
  let failed ← try
    let _ ← action
    pure false
  catch _ => pure true
  unless failed do fail "an altered record was accepted"

def review (t : Tools) (env : Env) (report : FilePath) : IO Unit := do
  let text ← run t.lean #["tools/Inspect.lean"] (env.push ("REPORT",some report.toString))
  ensure text "PASS"
  say text
  let here ← IO.Process.getCurrentDir
  sums report #[(here / "claims/reference.sha256").toString]
  let mut named : Map String := {}
  for row in lines (← read (report / "declarations.tsv")) do
    let [src,kind,mode,tag,name,_] := row.splitOn "\t" | fail "bad declaration"
    if tag == "named" then
      unless kind == "theorem" && mode == "safe" && !named.contains name do fail "invalid root"
      named := named.insert name src
  let claims := lines (← read "claims/claims.tsv")
  let mapping ← index named claims
  IO.FS.writeFile (report / "index.tsv") mapping
  let h::a::_ := claims | fail "expected a claim"
  let [id,n,r,s,l,c] := a.splitOn "\t" | fail "malformed claim"
  reject (index named [h,a,a])
  for changed in [[id,n,r,s,l,n],[id,n,r,s,l,"Unknown.name"],[id,n,r,"",l,c]] do
    reject (index named [h,String.intercalate "\t" changed])
  say s!"PASS {claims.length - 1} paired claims and four negative controls"

def trial (t : Tools) (env : Env) (args : Array String) :=
  run t.lean (#["--run","tools/Experiment.lean"] ++ args) env

def matchBytes (expected actual : FilePath) : IO Unit := do
  unless (← IO.FS.readBinFile expected) == (← IO.FS.readBinFile actual) do
    fail s!"output differs from {expected} at {actual}"

def worked (t : Tools) (env : Env) : IO String := do
  let s ← trial t env #["example"]
  unless s ++ "\n" == (← read "claims/example.txt") do
    fail s!"example differs from the recorded result\n{s}"
  return s

def exampleRun : IO Unit := do
  let t ← tools false
  let expected ← read "SHA256SUMS"
  verifyTree expected
  IO.FS.withTempDir fun tmp => do
    let env ← build t (tmp / "obj") false
    say (← worked t env)
  verifyTree expected

def executable (t : Tools) (env : Env) (tmp report : FilePath) : IO Unit := do
  let result ← worked t env
  IO.FS.writeFile (report / "example.txt") (result ++ "\n")
  say "PASS worked example, withdrawal, altered bytes and the order of recoding"
  let basis ← trial t env #["instructions"]
  ensure basis "1728 starts, 18432 groups, 9216 vacant, 55296 details, 5 invalid inputs"
  say basis
  let grid := report / "marks.txt"
  let _ ← trial t env #["marks",grid.toString]
  matchBytes "marks/grid.txt" grid
  say "PASS 81 marking tables from the three compiled operations"
  let here ← IO.Process.getCurrentDir
  for exampleName in ["federation","audit"] do
    let work := tmp / exampleName
    let file := exampleName ++ ".bin"
    let _ ← trial t env #[exampleName,work.toString]
    sums work #[(here / exampleName / "result.sha256").toString]
    IO.FS.writeBinFile (report / file) (← IO.FS.readBinFile (work / file))
    say s!"PASS {exampleName} reference digest"
  let cuts := tmp / "cuts"
  let notes ← trial t env #["custody","write",cuts.toString]
  ensure notes "PASS 18 changed CR1 records rejected"
  ensure notes "PASS substituted image, program, read, selector and owner withdrawal"
  matchBytes (cuts / "source.bin") (cuts / "model.bin")
  IO.FS.writeBinFile (report / "image.bin") (← IO.FS.readBinFile (cuts / "image.bin"))
  IO.FS.writeBinFile (report / "custody.bin") (← IO.FS.readBinFile (cuts / "source.bin"))
  sums report #[(here / "custody/result.sha256").toString]
  say "PASS 12,840 source and machine checkpoints, image, 18 receipt changes and authority controls"

def rust (src exe : String) : IO Unit := do
  let _ ← run "rustc" #["--edition=2024","-O","-Dwarnings",src,"-o",exe]

def comparePrograms (t : Tools) (env : Env) (tmp report : FilePath) : IO Unit := do
  let orbit := (tmp / "orbits").toString
  rust "marks/orbits.rs" orbit
  let checked ← run orbit #[(report / "marks.txt").toString]
  unless checked ++ "\n" == (← read "marks/observations.txt") do
    fail s!"unexpected result for the marking experiment\n{checked}"
  IO.FS.writeFile (report / "orbits.txt") (checked ++ "\n")
  say "PASS 531,441 triples, 525,625 pairs, 32,768 binary answers at width five and 3 changes"
  for (key,src) in [("federation","baseline"),("audit","ordinary")] do
    let tool := (tmp / src).toString
    let file := report / (key ++ ".bin")
    let other := tmp / (src ++ ".bin")
    rust s!"{key}/{src}.rs" tool
    let _ ← run tool #["write",other.toString]
    matchBytes file other
    let args := if key == "federation" then #["federation/PREDICTION.md"] else #[]
    let checks ← run tool (#["check",file.toString] ++ args)
    ensure checks (if key == "federation" then "flips each" else "eight changes rejected")
    say checks
    IO.FS.writeFile (report / (key ++ ".txt")) (checks ++ "\n")
  let target := tmp / "cargo"
  let _ ← run "cargo" #["build","--release","--frozen","--manifest-path","custody/Cargo.toml",
    "--target-dir",target.toString]
  let exe := (target / "release" / "read-custody").toString
  let image := (report / "image.bin").toString
  let modes := if t.native then ["model","native"] else ["model"]
  for mode in modes do
    let out := tmp / (mode ++ ".cr1")
    let checks ← run exe #[mode,image,out.toString]
    ensure checks "12840 checkpoints, 5293380 bytes"
    ensure checks "PASS program, read, selector"
    if mode == "native" then ensure checks "PASS linked normal return"
    IO.FS.writeFile (report / (mode ++ ".txt")) (checks ++ "\n")
    matchBytes (report / "custody.bin") out
    let text ← trial t env #["custody","check",out.toString]
    ensure text "PASS CR1 reader checked every job"
    say s!"PASS {mode} matches every job and every receipt"
  if !t.native then say "Skipped the hardware run. It requires Apple Silicon macOS."

def pass (t : Tools) (reuse rustChecks : Bool) (tmp : FilePath) : IO FilePath := do
  let here ← IO.Process.getCurrentDir
  let env ← build t (if reuse then here / "build/cache" else tmp / "obj") reuse
  let report := tmp / "report"
  review t env report
  let dir := tmp / "exports"
  let kernels ← run t.lean #["--run","tools/Kernels.lean",dir.toString] env
  say kernels
  IO.FS.writeFile (report / "checkers.txt") (kernels ++ "\n")
  IO.FS.writeBinFile (report / "proof.ndjson") (← IO.FS.readBinFile (dir / "proof.ndjson"))
  executable t env tmp report
  if rustChecks then comparePrograms t env tmp report
  return report

def files (dir : FilePath) : IO (Array String) := do
  return ((← dir.readDir).map (·.fileName)).qsort (· < ·)

def copyReport (source dest : FilePath) : IO Unit := do
  let names ← files source
  let values ← hashes (names.toList.map fun (name : String) => (source / name).toString)
  IO.FS.createDirAll dest
  let mut sums := ""
  for name in names do
    let p := source / name
    IO.FS.writeBinFile (dest / name) (← IO.FS.readBinFile p)
    sums := sums ++ s!"{values[p.toString]!}  {name}\n"
  IO.FS.writeFile (dest / "SHA256SUMS") sums
  say s!"Reports written to {dest}"

def replay (repeat_ reuse rustChecks requireNative : Bool) : IO Unit := do
  let t ← tools rustChecks
  if requireNative && !t.native then fail "the native comparison requires Apple Silicon macOS"
  let expected ← if reuse then pure "" else read "SHA256SUMS"
  if reuse then
    say "Development pass using trusted local objects. Use --repeat for a cold comparison."
  else
    verifyTree expected
  for dir in ["audit","federation","custody","marks"] do
    sums (FilePath.mk dir) #["forecast.sha256","sources.sha256"]
  sums "marks" #["result.sha256"]
  IO.FS.withTempDir fun dir => do
    let first ← pass t reuse rustChecks dir
    if repeat_ then
      IO.FS.withTempDir fun next => do
        say "Starting a second cold build"
        let second ← pass t false rustChecks next
        let names ← files first
        unless names == (← files second) do fail "different report inventories"
        for name in names do matchBytes (first / name) (second / name)
        say s!"PASS {names.size} identical reports and outputs across two cold runs"
    let variant := if !rustChecks then "lean" else if t.native then "native" else "model"
    copyReport first (FilePath.mk "build" / variant)
  unless reuse do verifyTree expected
  say "PASS replay"

def timing : IO Unit := do
  let _ ← tools true
  let expected ← read "SHA256SUMS"
  verifyTree expected
  sums "audit" #["forecast.sha256","sources.sha256"]
  IO.FS.withTempDir fun dir => do
    let tool := (dir / "ordinary").toString
    rust "audit/ordinary.rs" tool
    let data ← run tool #["scale"]
    let original := lines (← read "audit/scale.csv")
    let actual := lines data
    unless actual.length == original.length do fail "different scale grid"
    for a in actual, b in original do
      unless (a.splitOn ",").take 6 == (b.splitOn ",").take 6 do fail s!"tariff differs at {a}"
    IO.FS.createDirAll "build"
    IO.FS.writeFile "build/scale.csv" (data ++ "\n")
    verifyTree expected
    say "PASS scale counts. New elapsed samples in build/scale.csv"

private def expectFailure (action : IO α) (message : String) : IO Unit := do
  let err ← try
    let _ ← action
    pure ""
  catch e => pure e.toString
  unless err.contains message do fail s!"expected failure containing {message}\n{err}"

/-- The same importer, object cache and inspector run on a disposable project.
The three bad declarations are generated only for rejection, outside Result. -/
private def checkTools (t : Tools) (dir here : FilePath) : IO Unit := do
  for path in ["interaction","universal","claims"] do IO.FS.createDirAll path
  let root := "import ProbeParent\nimport ProbeSpare\n"
  let update := fun (body : String) => IO.FS.writeFile "universal/ProbeLeaf.lean"
    ("import Init\ndef testValue := 2\n" ++ body)
  let proof := "theorem valid : testValue = testValue := rfl\n"
  IO.FS.writeFile "Result.lean" root
  IO.FS.writeFile "interaction/ProbeSpare.lean" "import Init\ndef spare := true\n"
  IO.FS.writeFile "interaction/ProbeParent.lean" "import ProbeLeaf\ndef other := testValue\n"
  IO.FS.writeFile "claims/modules"
    "interaction/ProbeParent.lean\ninteraction/ProbeSpare.lean\nuniversal/ProbeLeaf.lean\n"
  IO.FS.writeFile "claims/theorems" "valid\n"
  update proof
  let manifest ← inventory
  IO.FS.writeFile "SHA256SUMS" manifest
  verifyTree manifest
  IO.FS.writeFile "extra" "not listed"
  expectFailure (verifyTree manifest) "source inventory"
  IO.FS.removeFile "extra"
  IO.FS.writeFile "Result.lean" "import ProbeMissing\n"
  expectFailure (verifyTree manifest) "source inventory"
  expectFailure project "missing source ProbeMissing"
  IO.FS.writeFile "Result.lean" "import Result\n"
  expectFailure project "cycle through Result"
  IO.FS.writeFile "Result.lean" root
  verifyTree manifest
  say "PASS extra and changed files, missing and cyclic imports"
  let path := dir / "build/cache"
  let all := ["ProbeLeaf","ProbeParent","ProbeSpare","Result"]
  let callers := ["ProbeLeaf","ProbeParent","Result"]
  let rebuild := fun (expected : List String) => do
    let (_,dirty,_) ← compile t path true
    unless dirty.size == expected.length && expected.all dirty.contains do
      fail s!"wrong rebuild set {dirty.toList}, expected {expected}"
  rebuild all
  rebuild []
  update (proof ++ "-- changed\n")
  rebuild callers
  IO.FS.writeFile (path / "ProbeLeaf.olean") "damaged object"
  rebuild callers
  IO.FS.writeFile (path / "cache.tsv") "other platform\n"
  rebuild all
  say "PASS warm cache, transitive rebuild, damaged object and changed platform"
  let inspect := fun () => do
    let (env,_,_) ← compile t path true
    run t.lean #[(here / "tools/Inspect.lean").toString]
      (env.push ("REPORT",some (dir / "build/report").toString))
  ensure (← inspect ()) "PASS 1 named theorems"
  for (source,issue) in [
    ("axiom assumed : True", "local axiom assumed"),
    ("theorem bad : True := sorryAx True false", "warning: declaration uses `sorry`"),
    ("noncomputable def picked : Nat := Classical.choice (inferInstance : Nonempty Nat)",
      "unapproved axiom Classical.choice")] do
    update (proof ++ source ++ "\n")
    expectFailure (inspect ()) issue
  update proof
  IO.FS.writeFile "Result.lean" (root ++ "def unindexed := 2\n")
  expectFailure (inspect ()) "Result must only import"
  IO.FS.writeFile "Result.lean" root
  IO.FS.writeFile "claims/theorems" "absent\n"
  expectFailure (inspect ()) "missing theorem absent"
  say "PASS local axiom, proof hole, choice, extra root definition and missing theorem rejected"

def controls : IO Unit := do
  let t ← tools false
  let here ← IO.Process.getCurrentDir
  IO.FS.withTempDir fun temp => do
    let dir ← IO.FS.realPath temp
    try
      IO.Process.setCurrentDir dir
      checkTools t dir here
    finally IO.Process.setCurrentDir here

end Replay

def main : List String → IO Unit
  | [] => Replay.replay false false true false
  | ["--example"] => Replay.exampleRun
  | ["--controls"] => Replay.controls
  | ["--dev"] => Replay.replay false true true false
  | ["--lean"] => Replay.replay false false false false
  | ["--repeat"] => Replay.replay true false true false
  | ["--repeat","--native"] => Replay.replay true false true true
  | ["--timing"] => Replay.timing
  | ["--inventory"] => do IO.print (← Replay.inventory)
  | _ => Replay.fail "lean --run Replay.lean [--example | --controls | --dev | --lean | --repeat [--native] | --timing | --inventory]"
