import Result
import Lean

/-! Read kernel declarations after elaboration. This file is a reporting
tool. No proof imports it or depends on an inspection result. -/

open Lean Elab Command System
namespace Inspect

set_option pp.fullNames true
set_option pp.universes true
set_option backward.match.sparseCases false

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def clean (s : String) : String :=
  ((s.replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

/- A prefix code for closed kernel types. Bound variables use their de Bruijn
   indices. Local names and elaborator metadata do not enter the contract.
   Keep universe parameters, binder modes and every constant argument. -/
namespace Signature
set_option backward.match.sparseCases false

private def number (s : String) (n : Nat) := (s ++ toString n).push ':'

private def atom (s v : String) : String :=
  let escaped := v.quote
  number s escaped.utf8ByteSize ++ escaped

private def name : Name → String → String
  | .anonymous, s => s.push 'z'
  | .str p x, s => atom (name p (s.push 's')) x
  | .num p i, s => number (name p (s.push 'n')) i

private def level : Level → String → String
  | .zero, s => s.push '0'
  | .succ l, s => level l (s.push '+')
  | .max x y, s => level y (level x (s.push 'M'))
  | .imax x y, s => level y (level x (s.push 'I'))
  | .param n, s => name n (s.push 'P')
  | .mvar _, s => s.push '?' -- rejected before encoding

private def mode : BinderInfo → Char
  | .default => 'e'
  | .implicit => 'i'
  | .strictImplicit => 's'
  | .instImplicit => 'c'

private def term : Expr → String → String
  | .bvar i, s => number (s.push 'v') i
  | .sort l, s => level l (s.push 'u')
  | .const n ls, s => ls.foldl (fun a l => level l a)
      (number (name n (s.push 'c')) ls.length)
  | .app f x, s => term x (term f (s.push 'a'))
  | .lam _ d b k, s => term b (term d ((s.push 'l').push (mode k)))
  | .forallE _ d b k, s => term b (term d ((s.push 'p').push (mode k)))
  | .letE _ d v b nd, s => term b (term v (term d (s.push (if nd then 'L' else 'D'))))
  | .lit (.natVal n), s => number (s.push 'n') n
  | .lit (.strVal x), s => atom (s.push 's') x
  | .proj n i x, s => term x (number (name n (s.push 'j')) i)
  | .mdata _ x, s => term x s
  | .fvar _, s | .mvar _, s => s.push '?' -- rejected before encoding

def encode (c : ConstantInfo) : String :=
  let params := c.levelParams.foldl (fun a n => name n a)
    (number (name c.name "v1:") c.levelParams.length)
  term c.type params


def body (c : ConstantInfo) : String :=
  match c with
  | .defnInfo d => term d.value ""
  | .opaqueInfo d => term d.value ""
  | _ => "-"

end Signature

def lines (file : FilePath) : IO (List String) := do
  let text ← IO.FS.readFile file
  return text.trimAsciiEnd.toString.splitOn "\n"

def names (xs : Array Name) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map fun n => clean n.toString).toList

def inspect : CommandElabM Unit := do
  let some dir ← IO.getEnv "REPORT" | throwError "set REPORT to an empty output directory"
  let out := FilePath.mk dir
  IO.FS.createDirAll out
  let census ← IO.FS.Handle.mk (out / "declarations.tsv") .write
  let edges ← IO.FS.Handle.mk (out / "dependencies.tsv") .write
  let signatures ← IO.FS.Handle.mk (out / "signatures.tsv") .write
  let definitions ← IO.FS.Handle.mk (out / "definitions.tsv") .write
  let types ← IO.FS.Handle.mk (out / "statements.txt") .write
  let env ← getEnv
  let some main := env.getModuleIdx? `Result | throwError "missing proof root"
  unless env.header.moduleData[main.toNat]!.constants.isEmpty do
    throwError "Result must only import the proof modules"
  let roots ← lines "claims/theorems"
  let wanted := NameSet.ofList (roots.map String.toName)
  unless wanted.size == roots.length && !roots.isEmpty do throwError "duplicate or empty theorem index"
  let paths ← lines "claims/modules"
  let mut modules : NameMap String := {}
  for path in paths do
    let some base := (FilePath.mk path).fileStem | throwError "bad module {path}"
    let name := base.toName
    if modules.contains name then throwError "duplicate module {name}"
    modules := modules.insert name path
  unless modules.size > 0 do throwError "no proof modules"
  let mut count : Nat := 0
  let mut helpers : Nat := 0
  let mut seen : NameSet := {}
  let mut all : NameSet := {}
  for (name,path) in modules do
    let some idx := env.getModuleIdx? name | throwError "missing module {name}"
    let decls := env.header.moduleData[idx.toNat]!.constants
    for c in decls.qsort (fun a b => Name.lt a.name b.name) do
      let n := c.name
      if all.contains n then throwError "duplicate declaration {n}"
      all := all.insert n
      if c.isAxiom then throwError "local axiom {n}"
      let mode := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"
      let root := wanted.contains n
      if (c.isTheorem && mode != "safe") || (root && !c.isTheorem) then
        throwError "invalid theorem {n}"
      if c.type.hasFVar || c.type.hasMVar || c.type.hasLevelMVar || c.type.hasLooseBVars then
        throwError "open type {n}"
      let ax := (← collectAxioms n).qsort Name.lt
      for a in ax do
        unless a == ``propext || a == ``Quot.sound do
          throwError "unapproved axiom {a} in {n}"
      if root then
        seen := seen.insert n
        let fmt ← liftTermElabM do PrettyPrinter.ppExpr c.type
        types.putStrLn s!"{path}\n{n}\n{fmt.pretty 100}\n"
      if mode != "safe" then helpers := helpers+1
      let tag := if root then "named" else "-"
      let id := clean n.toString
      census.putStrLn s!"{path}\t{kind c}\t{mode}\t{tag}\t{id}\t{names ax}"
      signatures.putStrLn s!"{id}\t{Signature.encode c}"
      let body := Signature.body c
      if body != "-" then definitions.putStrLn s!"{id}\t{body}"
      for dep in c.getUsedConstantsAsSet.toArray.qsort Name.lt do
        let some mi := env.getModuleIdxFor? dep | throwError "unknown reference {dep}"
        let owner := env.header.moduleNames[mi.toNat]!
        unless modules.contains owner || (`Init).isPrefixOf owner do
          throwError "dependency outside the inspected sources and Init at {n} → {dep} in {owner}"
        edges.putStrLn s!"{id}\t{owner}\t{clean dep.toString}"
      count := count+1
  for n in wanted do
    unless seen.contains n do throwError "missing theorem {n}"
  for file in [census, edges, signatures, definitions, types] do file.flush
  logInfo m!"PASS {seen.size} named theorems in {modules.size} modules, {count} declarations, including {helpers} compiler helpers"

run_cmd inspect

end Inspect
