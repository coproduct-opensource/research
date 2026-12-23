import MarkSwitch
import MarkTrial

/-! The same service which hosts the review compiler can perform
an optimal marking audit. Every checked prefix has one origin per
output along granted edges. The conservation statement includes
retirements. Progress and truth of instrumentation are separate. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats
open Catena.Instructions

universe u v w
variable {K : Kit} {C : Frame.{u,v}} {M : Display C K}

theorem marking_theorem {X Y : Diagram layers} {m : Nat} {a : Audit.Batch m}
    (d : Machine M) (names : M.Covers) (v : Saving M a) (s : Match M v) :
    ∃ Z, ∃ i : Iso (C:=model) (M.form Z).val five, ∃ R, loadKit d i = some R ∧
      R.length = 3 ∧ Sufficient R ∧
      (∀ U : Tests card, Sufficient U → R.length ≤ U.length) ∧
      ∀ (r : Rule X Y) (F : Transfer card X Y), Trace R X Y r F →
        ∃ f, F = wires f ∧ Approved f r ∧
          (∀ g, F = wires g → f = g) ∧ ∀ p, Conserves F p ∧ units Y p = units X p := by
  obtain ⟨Z,⟨i⟩⟩ := name names ((stored M names (supplies d) v).mp s) five
  exact ⟨Z,i,kit,loaded d i,rfl,three_suffice,necessary,fun _ _ => safe_prefix three_suffice⟩

end Catena.Marks
