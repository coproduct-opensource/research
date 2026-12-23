import TableNames
import TableSeparation
import ScopeFundamental

/-! The threshold with no assumption of arbitrary table installation.
    One saved review and one matching request at a named ledger
    suffice. All checks refer to the same two observations. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


universe w

variable (M : Display C K) (same : M.Detects) (names : M.Covers) (ops : LocalEdits M)
variable {s : Nat} {seed : Audit.Batch s} (v : Saving M seed)

include M v in
theorem recorded : Custody.Saved K seed :=
  ⟨v.desk,v.lawful,v.less,_,(M.form v.file).property,⟨v.ledger⟩⟩

theorem local_pilot (names : M.Covers) (ops : LocalEdits M) (v : Saving M seed) :
    Match M v ↔ Audit.Geometry.Pilot K seed := by
  refine ⟨pilot M names ops v,?_⟩
  exact fun t => (stored M names ops v).mpr ((Audit.Geometry.one_saving _ _).mp t).1

theorem threshold :
    (Match M v ↔ Elementary C) ∧
    (Match M v ↔ PortableJoins C ∧ Offline C) ∧
    (Match M v ↔ Nonempty (Comparison.Interpretation C model)) ∧
    (Match M v ↔ Custody.Consequences.{u,v,w} (presenter M same names ops)) := by
  let P := presenter M same names ops
  have r := recorded M v
  have t := Custody.threshold P r
  have q := local_pilot M names ops v
  exact ⟨q.trans t.2.1,q.trans t.2.2.1,q.trans t.2.2.2.2,
    q.trans (Custody.representation P r).2.2⟩

/-- The failure can occur even if named programs can be filtered,
    the paid bound is exact, and one service achieves a strict saving. -/
theorem obstruction (k : Key) (a : Audit.Batch 2) :
    ∃ (D : Frame.{1,0}) (N : Display D Formats.all) (t : Saving N a),
      N.Detects ∧ N.Covers ∧ Match N t ∧
      (∀ i, Allows N i ↔ k ≠ i) ∧
      ¬ Nonempty (Uniform N) ∧ ¬ Elementary D := by
  let n := Models.service k
  have m := Models.independent k a
  exact ⟨_,n,Models.quick k a,m.1,m.2.1,m.2.2.2.1,m.2.2.1,
    fun q => Models.no_adapter k ((uniform n).mpr q),Models.no_semantics k⟩

end Catena.Instructions
