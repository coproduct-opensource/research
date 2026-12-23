import Result

/-! Executable checks for four experiments. All outputs are synthetic. -/

namespace Example

open Catena Catena.Custody Catena.Interaction.Storage

def plan : Term 2 := ⟨Audit.aFirst, []⟩
def bytes := emit (normalize plan)

def request (label : String) (w : Audit.Input 2) (o : Offer)
    (terms := Audit.tied) (program := bytes) : IO Unit := do
  let some t := checkedRun (Audit.plain 2) terms plan w o program
    | IO.println s!"{label} | rejected before execution"
  let path := match t.route with
    | .share => "share"
    | .copy => "copy"
    | .refuse => "refuse"
  let probes := t.probes.map fun (i, b) => s!"{i.val}={b}"
  IO.println s!"{label} | handle {t.handle.val} | {String.intercalate ", " probes} | work {t.bill.work}, time {t.bill.time} | {path}"

open Catena.Marks Catena.Marks.Trial Catena.Universal.Finite Ink

def showDye : Dye → Char
  | .a => 'a'
  | .b => 'b'
  | .c => 'c'
  | .d => 'd'
  | .e => 'e'

def showInk : Ink → Char
  | blank => '0'
  | red => '1'
  | blue => '2'

def paint (d : Drawing) : String :=
  String.ofList ([blank,red,blue].map fun x => showDye (d.read true x))

def run : IO Unit := do
  IO.println s!"CA1 bytes (decimal) {bytes.map UInt8.toNat}"
  request "both rights" (0,true) all
  request "copy only" (0,true) ⟨false,true⟩
  request "no route" (0,true) Custody.none
  request "early stop" (0,false) all
  request "read withdrawn" (0,true) all Audit.withheld
  request "byte removed" (0,true) all Audit.tied bytes.tail
  let some rs := fromRows | throw <| IO.userError "cannot install the marking tests"
  let majority := rule 0 0 0 0
  IO.println "Images of abcde and 012. Does the extra majority output commute?"
  for r in rs, name in ["spin","exchange","merge"] do
    let privateMarks := String.ofList (labels.map fun x => showDye (own r x))
    let publicMarks := String.ofList ([blank,red,blue].map fun i => showInk (see r i))
    IO.println s!"{name} | {privateMarks} | {publicMarks} | {passes majority r}"
  let left := paint (switch (through allThree merge))
  let right := paint (through (switch allThree) merge)
  IO.println s!"abc | merge then switch = {left} | switch then merge = {right}"

end Example

def main : List String → IO Unit
  | ["example"] => Example.run
  | ["marks",file] => IO.FS.writeFile file Catena.Marks.Trial.grid
  | ["instructions"] => Catena.Instructions.test
  | ["federation",dir] => Catena.Federation.writeSheet dir
  | ["audit",dir] => Catena.Audit.emitSheet dir
  | "custody" :: args => Catena.Custody.Trial.cli args
  | _ => throw <| IO.userError
      "expected example, marks FILE, instructions, federation NEW_DIR, audit NEW_DIR, custody write NEW_DIR or custody check FILE"
