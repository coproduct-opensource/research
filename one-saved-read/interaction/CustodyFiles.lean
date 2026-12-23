import CustodyPlayback

/-! The runner writes only new files. The offline reader bounds
    each synthetic frame before allocating or decoding its contents.
    The serial and checkpoint come from the independent schedule. -/
set_option backward.match.sparseCases false
namespace Catena.Custody.Trial

open Catena.Interaction.Storage Catena.Interaction.Storage.Record
open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

def octets (bs : Bytes) := bs.foldl ByteArray.push ByteArray.empty

def writePacket (f : IO.FS.Handle) (bs : Bytes) : IO Unit := do
  unless bs.length ≤ 4096 do throw <| IO.userError "receipt too large"
  f.write (octets (packet bs))

def readPacket (f : IO.FS.Handle) : IO Bytes := do
  let header ← f.read 4
  let some (n,[]) := le32.read header.toList | throw <| IO.userError "bad CR1 length"
  unless n.toNat ≤ 4096 do throw <| IO.userError "receipt exceeds trial bound"
  let bytes ← f.read n.toNat.toUSize
  unless bytes.size = n.toNat do throw <| IO.userError "short CR1 record"
  return bytes.toList

def rowError (serial : Nat) (pt : Point) (msg : String) :=
  IO.userError s!"job {serial} {repr pt} {msg}"

def writeSources (f : IO.FS.Handle) (z : Test) (serial : Nat) : IO Nat := do
  let points := markers z
  for pt in points do
    writePacket f (forecast serial batch (limits z.script) (policy z) z.job pt)
  return points.length

def checkFile (f : IO.FS.Handle) (z : Test) (serial : Nat) : IO Nat := do
  let points := markers z
  for pt in points do
    let bs ← readPacket f
    unless (review z serial pt bs).isSome do throw <| rowError serial pt "wrong receipt"
  return points.length

def writeMachine (f : IO.FS.Handle) (z : Test) (serial : Nat) : IO Nat := do
  let some entries := stages z | throw <| IO.userError s!"job {serial} failed to lower"
  let points := markers z
  unless entries.length = points.length do throw <| IO.userError s!"job {serial} lost a cut"
  for pt in points, r in entries do
    let bs := receiptBytes z serial r
    writePacket f bs
    unless agrees z serial pt r do throw <| rowError serial pt "unreachable prefix"
  return entries.length

def stream (f : IO.FS.Handle) (act : IO.FS.Handle → Test → Nat → IO Nat) : IO Unit := do
  let mut jobs := 0
  let mut lines := 0
  for z in cases do
    jobs := jobs+1
    lines := lines + (← act f z jobs)
  IO.println s!"{jobs} jobs, {lines} checkpoints"
  unless jobs = 1728 ∧ lines = 12840 do throw <| IO.userError "forecast counts differ"

def verifyStream (path : System.FilePath) : IO Unit := do
  IO.FS.withFile path .read fun f => do
    stream f checkFile
    unless (← f.read 1).isEmpty do throw <| IO.userError "extra bytes after stream"
  IO.println "PASS CR1 reader checked every job, prefix, effect, bill and receipt"

def generateFiles (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then throw <| IO.userError s!"existing directory {dir}"
  IO.FS.createDir dir
  IO.FS.withFile (dir.toString ++ "/image.bin") .writeNew fun f =>
    f.write (octets Arm.image)
  IO.println "Guarded source"
  IO.FS.withFile (dir.toString ++ "/source.bin") .writeNew fun f => do stream f writeSources; f.flush
  IO.println "Ticket compiler, CA1 and ARM64"
  IO.FS.withFile (dir.toString ++ "/model.bin") .writeNew fun f => do stream f writeMachine; f.flush

end Catena.Custody.Trial
