import MarkFew
import TableExecution
import SuccessiveViews

/-! A second test of the same service boundary. A client can look
for a calibrated audit of counts and require the ability to select
one private mark from siblings. No saving or elementary structure
is built into this request. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats
open Catena.Instructions

universe u v w
variable {K : Kit} {C : Frame.{u,v}} {M : Display C K}

def Monitors (M : Display C K) :=
  ∃ Z : C.Obj, ∃ R : Tests (layered (M.form Z).val), Sufficient R ∧
    ∃ x y, x ≠ y ∧ (M.form Z).val.report x = (M.form Z).val.report y ∧ Selects M Z x

theorem another {A : Site} (b : Public A) (x : A.owner.val) :
    ∃ z, A.report x ≠ A.report z := by
  obtain ⟨p,u⟩ := b
  by_cases eq : A.report x = A.report (p .blank)
  · exact ⟨p .red,fun h => Ink.noConfusion (u (eq.symm.trans h))⟩
  · exact ⟨_,eq⟩

theorem unbounded (names : M.Covers) (ops : LocalEdits M) (h : Monitors M) :
    Formats.Complete K := by
  obtain ⟨Z,R,s,x,y,k,e,q⟩ := h
  have b := ((two_levels _).mp ⟨R,s⟩).1
  obtain ⟨z,t⟩ := another b x
  exact Audit.Geometry.from_filter (M.form Z).property e k t
    ((selection M names ops Z x).mp q)

theorem name (names : M.Covers) (h : Formats.Complete K) (A : Site) :
    ∃ Z : C.Obj, Nonempty (Iso (C:=model) (M.form Z).val A) := by
  obtain ⟨H,t,⟨i⟩⟩ := h A
  obtain ⟨Z,⟨j⟩⟩ := names ⟨H,t⟩
  exact ⟨Z,⟨Comparison.linkIso j i⟩⟩

theorem carry {A : Site} (i : Iso (C:=model) A five) :
    Public A ∧ Catena.Marks.Private A := by
  have h := (layers_iff five).mp (code three_suffice)
  obtain ⟨⟨p,u⟩,⟨q,v,e⟩⟩ := h
  have l (x) : i.to.owner (i.back.owner x) = x :=
    congrArg (fun m : Move five five => m.owner x) i.returnTrip
  have t (x) : i.to.guest (i.back.guest x) = x :=
    congrArg (fun m : Move five five => m.guest x) i.returnTrip
  refine ⟨⟨fun c => i.back.owner (p c),?_⟩,⟨fun c => i.back.owner (q c),?_,?_⟩⟩
  · intro x y a
    change A.report (i.back.owner (p x)) = A.report (i.back.owner (p y)) at a
    rw [i.back.preserves,i.back.preserves] at a
    exact u ((t _).symm.trans ((congrArg i.to.guest a).trans (t _)))
  · intro x y a
    exact v ((l _).symm.trans ((congrArg i.to.owner a).trans (l _)))
  · intro x y
    exact (i.back.preserves _).trans ((congrArg i.back.guest (e _ _)).trans
      (i.back.preserves _).symm)

theorem capability (names : M.Covers) (ops : LocalEdits M) :
    Monitors M ↔ Formats.Complete K := by
  refine ⟨unbounded names ops,?_⟩
  intro h
  obtain ⟨Z,⟨i⟩⟩ := name names h five
  obtain ⟨b,⟨p,u,e⟩⟩ := carry i
  obtain ⟨R,k⟩ := (two_levels _).mpr ⟨b,p,u,e⟩
  refine ⟨Z,R,k,p .blank,p .red,fun a => Ink.noConfusion (u a),e _ _,?_⟩
  apply (selection M names ops _ _).mpr
  exact fun _ f g => Audit.Geometry.recovered h f (M.form Z).property g _

end Catena.Marks
