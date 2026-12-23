import MarkControls

/-! Install the three operations through the same checked instructions
and on the same service as the optimizing compiler. The operations
test passive markings. The machine code for a review is unchanged. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats
open Catena.Instructions

universe u v w
variable {K : Kit} {C : Frame.{u,v}} {M : Display C K}

variable {Z : C.Obj} {m n : Nat} {seed : Audit.Batch m}

def installOne (d : Machine M) (i : Iso (C:=model) (M.form Z).val five)
    (r : Op) : Option Op :=
  (Instructions.realize d i i (lowerMap r)).map lift

theorem exact_install (d : Machine M) (i : Iso (C:=model) (M.form Z).val five)
    (r : Op) : installOne d i r = some r := by
  rw [installOne,realized,Option.map_some,lifts]

def loadKit (d : Machine M) (i : Iso (C:=model) (M.form Z).val five) :=
  kit.mapM (installOne d i)

theorem loaded (d : Machine M) (i : Iso (C:=model) (M.form Z).val five) :
    loadKit d i = some kit := by
  have e : installOne d i = some := funext (exact_install d i)
  rw [loadKit,e]
  rfl

def Hosted (d : Machine M) :=
  ∃ Z, ∃ i : Iso (C:=model) (M.form Z).val five,
    ∃ R, loadKit d i = some R ∧ R.length = 3 ∧ Sufficient R

theorem host (d : Machine M) (names : M.Covers) (ok : Monitors M) : Hosted d := by
  obtain ⟨Z,⟨i⟩⟩ := name names ((capability names (supplies d)).mp ok) five
  exact ⟨Z,i,kit,loaded d i,rfl,three_suffice⟩

theorem shared_service (d : Machine M) (same : M.Detects) (names : M.Covers)
    (v : Saving M seed) :
    (Monitors M ↔ Match M v) ∧ (Monitors M ↔ Elementary C) ∧
    (Monitors M ↔ Low M) ∧ (Monitors M → Hosted d) := by
  have h := (capability names (supplies d)).trans (stored M names (supplies d) v).symm
  exact ⟨h,h.trans (Instructions.threshold.{u,v,0} M same names (supplies d) v).1,
    (enough_for_formats names (supplies d)).symm,host d names⟩

theorem run_both (d : Machine M) (same : M.Detects) (names : M.Covers)
    (v : Saving M seed) (s : Match M v)
    (a : Audit.Batch n) (b : Custody.Fits n) (z : Fin n)
    (c : Audit.Terms n) (desk : Audit.Desk n) (ok : Audit.Meets a c desk)
    (guards : List Interaction.Storage.Offer) :
    Hosted d ∧
    ∃ t : Custody.Term n, ∃ h : Custody.Admitted c t, t.guards = guards ∧
      Audit.Refines t.plan desk ∧ Audit.AtMost c.price (Audit.compile t.plan) desk ∧
      Audit.Optimal a c (Audit.compile t.plan) ∧ Executable.{u,v,w} d same names a c t h := by
  have m := (shared_service d same names v).1.mpr s
  exact ⟨host d names m,solve d same names v s a b z c desk ok guards⟩

end Catena.Marks
