import ScopeFundamental

/-! The two-slot calibration grid. Each script passes admission under
    its own published terms, for every list of extra route guards. -/
set_option backward.match.sparseCases false
namespace Catena.Custody.Trial

open Catena.Interaction.Storage Catena.Interaction.Storage.Record
open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

inductive Script where
  | a | b | index

def limits : Script → Audit.Terms 2
  | .a => Audit.early
  | .b => Audit.tied
  | .index => Audit.free

def order : Script → Audit.Plan 2
  | .a => Audit.aFirst
  | .b => Audit.bFirst
  | .index => Audit.indexed 2

structure Test where
  script : Script
  veto : Offer
  job : Job 2

def policy (z : Test) : Term 2 := ⟨order z.script,[all,z.veto,all]⟩

def batch := Audit.plain 2

def program (z : Test) :=
  generate (policy z) (Audit.Geometry.book batch (limits z.script) (order z.script))

attribute [local instance] Audit.allowedDec

theorem safe_case (z : Test) : Admitted (limits z.script) (policy z) := by
  apply (admitted _ _).mp
  change Audit.Allowed (limits z.script) (order z.script)
  cases z.script <;> decide

theorem two : Fits 2 := by unfold Fits; decide

theorem emitted (z : Test) : program z = emit (normalize (policy z)) :=
  congrArg emit (specializes batch (safe_case z))

def regs : Arm.Core := ⟨fun _ => 0x55aa1234,false,true,false,[]⟩

def runner (z : Test) : Device := ⟨program z,Arm.image,regs,Option.none⟩

def exec (z : Test) :=
  drive batch (limits z.script) (policy z) z.job (runner z)

theorem evidence (z : Test) (k : When) (serial : Nat) :
    ∃ r, exec z k = some r ∧
      inspectSlip serial batch (limits z.script) (policy z) z.job (mark r.moment)
        (encode (receiptOf serial (policy z) z.job r)) = some (receiptOf serial (policy z) z.job r) := by
  obtain ⟨r,e,_⟩ := invoked (safe_case z) batch z.job (runner z) two installed_image (emitted z) k
  refine ⟨r,e,returned_receipt two (safe_case z) batch serial z.job regs k ?_⟩
  rw [runner,emitted] at e
  exact e

def layout (o : Offer) (size : Word) : Memory
  | 3 => size
  | 4 => if o.share then 1 else 0
  | 5 => if o.copy then 1 else 0
  | i => loan i

def actionCase (w : Audit.Input 2) (o : Offer) (stamp : Nat × Bool) (p : Word × Word) :
    Job 2 :=
  { testJob stamp.2 stamp.1 with input := w,mem := layout o p.1,req := ⟨9,p.2,73⟩ }

def options := [none,copiedOnly,sharedOnly,all]

def cases : List Test :=
  [Script.a,.b,.index].flatMap fun s =>
    [0,1].flatMap fun i =>
      [false,true].flatMap fun y =>
        options.flatMap fun g =>
          options.flatMap fun o =>
            [(2,false),(3,false),(3,true)].flatMap fun f =>
              [(1,0),(2,0),(2,1)].map fun m =>
                ⟨s,g,actionCase (i,y) o f m⟩

def packet (bs : Bytes) := le32.push bs.length.toUInt32 bs

def receiptBytes (z : Test) (serial : Nat) (r : Entry 2) :=
  encode (receiptOf serial (policy z) z.job r)

end Catena.Custody.Trial
