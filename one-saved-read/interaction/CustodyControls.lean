import CustodyFiles

/-! Negative controls for the offline and online interfaces.
    The receipt tests include well-formed re-encodings. Only the
    fixed image can be dispatched. No altered bytes execute. -/
set_option backward.match.sparseCases false
namespace Catena.Custody.Trial

open Catena.Interaction.Storage Catena.Interaction.Storage.Record
open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

def wrongProgram (bs : Bytes) := 0 :: bs.drop 1

def controls (s : Slip 2) (x : Trace 2) (es : List Access) (q : Word) :
    List (String × Bytes) :=
  let b := s.binding
  let changed (v : Binding) := encode {s with binding := v}
  let log (y : Trace 2) := encode {s with moment := .custody y es (some q)}
  [("serial",changed {b with serial := b.serial+1}),
   ("portable",changed {b with plan := wrongProgram b.plan}),
   ("native",changed {b with image := wrongProgram b.image}),
   ("request",changed {b with who := {b.who with value := 74}}),
   ("pre-state",changed {b with before := b.before.drop 1}),
   ("handle",log {x with handle := 1}),
   ("probe",log {x with probes := [(0,false),(1,true)]}),
   ("verdict",log {x with answer := false}),
   ("route",log {x with route := .copy}),
   ("order",encode {s with moment := .custody x es.reverse (some q)}),
   ("reply",encode {s with moment := .custody x es (some 2)}),
   ("post-state",encode {s with state := 0 :: s.state.drop 1}),
   ("work",encode {s with charge := ⟨s.charge.work+1,s.charge.time⟩}),
   ("time",encode {s with charge := ⟨s.charge.work,s.charge.time+1⟩}),
   ("debit",encode {s with debit := 0}),
   ("stamp",encode {s with stamp := Option.none}),
   ("short",(encode s).dropLast),("trailing",encode s ++ [0])]

def faults : IO Unit := do
  let u := testJob false 2
  let z : Test := ⟨.a,all,u⟩
  let some r := exec z .returned | throw <| IO.userError "missing shared edit"
  let .custody x es (some q) := r.moment | throw <| IO.userError "missing reply"
  unless q = 1 ∧ r.debit = 1 ∧ x.bill = Audit.invoice 2 do
    throw <| IO.userError "missing charge"
  let slip := receiptOf 1 (policy z) u r
  unless (review z 1 .returned (encode slip)).isSome do throw <| IO.userError "wrong original"
  let tests := controls slip x es q
  for (name,wire) in tests do
    if wire = encode slip ∨ (review z 1 .returned wire).isSome then
      throw <| IO.userError s!"ineffective change {name}"
  IO.println s!"PASS {tests.length} changed CR1 records rejected"
  let d := runner z
  let run := fun device => drive batch (limits z.script) (policy z) u device .returned
  unless (run {d with image := wrongProgram d.image}).isNone ∧
    (run {d with bytes := wrongProgram d.bytes}).isNone ∧
    (drive batch Audit.withheld (policy z) u d .returned).isNone do
    throw <| IO.userError "changed program or withdrawn read admitted"
  let some y := run {d with substitute := some 2} | throw <| IO.userError "lost custody bill"
  unless y.charge = x.bill ∧ y.moment.events = [] ∧ y.debit = 0 ∧
      y.moment.reply.isNone ∧ y.stamp.isNone ∧ snapshot15 y.post = snapshot15 u.mem do
    throw <| IO.userError "changed proposal altered data or escaped the audit charge"
  let some denied := drive batch Audit.early (policy z) (u.narrow none) d .returned |
    throw <| IO.userError "missing denial"
  unless denied.moment.reply = some 0 ∧ denied.moment.events = [] do
    throw <| IO.userError "withdrawal did not hold"
  IO.println "PASS substituted image, program, read, selector and owner withdrawal"

def cli : List String → IO Unit
  | ["write",dir] => do generateFiles dir; faults
  | ["check",file] => verifyStream file
  | ["controls"] => faults
  | _ => throw <| IO.userError "expected custody write NEW_DIR, check FILE or controls"

end Catena.Custody.Trial
