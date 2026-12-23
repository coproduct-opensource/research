import TableExecution
import TableComposition

/-! Separate the authorization bound, instruction set and ability
    to store the result of matching. Uniform code for the displayed
    formats does not imply closure under new types. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


open Audit.Geometry

def sampleRun (a : Audit.Batch 2) :
    Saving (literal noMixed).toDisplay a where
  desk := oneCall
  lawful := (indexed_ok a).1
  less := (Models.quick .start a).less
  file := ⟨file (Audit.indexed 2),.inr fun z => ⟨(z,true),rfl⟩⟩
  ledger := original
  slot := 0

theorem local_only (a : Audit.Batch 2) :
    Nonempty (Machine (literal noMixed).toDisplay) ∧
    LocalEdits (literal noMixed).toDisplay ∧
    ¬ Match (literal noMixed).toDisplay (sampleRun a) ∧
    ¬ Elementary (frame noMixed) := by
  let p := literal noMixed
  let d := reference noMixed
  have e := (threshold.{1,0,0} _ p.same p.available (supplies d) (sampleRun a)).1
  exact ⟨⟨d⟩,supplies d,fun t => (no_filter a).2.2 (e.mp t),(no_filter a).2.2⟩

/-- Sharpness for these operations, as a test between named interfaces.
    The same service has every format and can still answer every
    public request book using its unrestricted names. -/
theorem separation (k : Key) (a : Audit.Batch 2) :
    (∀ i, Allows (Models.service k) i ↔ k ≠ i) ∧
    (∀ Y x, Selects (Models.service k) Y x) ∧
    Match (Models.service k) (Models.quick k a) ∧
    Models.Handles k ∧
    (∀ {n : Nat} (b : Audit.Batch n) (c : Audit.Terms n) (s : Audit.Plan n),
      Can (Models.service k) (Models.plain (publicInput s))
        (Models.plain (tickets (questions n))) (book b c s)) ∧
    ¬ Nonempty (Uniform (Models.service k)) ∧
    ¬ Elementary (Models.frameFor k) :=
  ⟨Models.deleted k,Models.filters k,Models.small k a,Models.prices k,
    fun _ _ s => Models.book_runs k _ _ s,
    fun u => Models.no_adapter k ((uniform _).mpr u),Models.no_semantics k⟩

end Catena.Instructions
