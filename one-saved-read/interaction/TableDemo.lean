import TableBoundary
import CustodyControls

/-! On the two-slot trial, begin with ordinary row lists and emit
    CA1 through the small instruction set. The installed device is
    unchanged at every prefix, including the bindings on receipts. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


open Audit.Geometry
open Custody.Trial
variable {n : Nat}

def localName (A : Site) : Local Formats.all := ⟨A,trivial⟩

def build (a : Audit.Batch n) (c : Audit.Terms n) (t : Custody.Term n) : Option (List UInt8) :=
  Instructions.lower (reference Formats.all) a c t
    (X:=localName (publicInput t.plan))
    (Y:=localName (tickets (questions n)))
    (Comparison.identity _) (Comparison.identity _)

def assemble (z : Test) := build batch (limits z.script) (policy z)

theorem trial_program (z : Test) : assemble z = some (program z) := by
  have h := selected (reference Formats.all) batch (safe_case z)
    (X:=localName (publicInput (policy z).plan))
    (Y:=localName (tickets (questions 2)))
    (Comparison.identity _) (Comparison.identity _)
  rw [emitted]
  exact h

def invoke (z : Test) (k : Custody.When) := (assemble z).bind fun bs =>
  Custody.drive batch (limits z.script) (policy z) z.job {runner z with bytes := bs} k

theorem trial_cut (z : Test) (k : Custody.When) (serial : Nat) :
    ∃ r, invoke z k = some r ∧
      review z serial (Custody.mark r.moment) (receiptBytes z serial r) =
        some (Custody.receiptOf serial (policy z) z.job r) := by
  rw [invoke,trial_program,Option.bind_some]
  exact evidence z k serial

theorem length (z : Test) :
    (compile (book batch (limits z.script) (policy z).plan)).length = 48 := by
  rw [size]; rfl

end Catena.Instructions
