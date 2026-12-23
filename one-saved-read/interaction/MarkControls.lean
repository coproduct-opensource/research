import MarkMenus
import MarkVacant
import FilterLimits

/-! Counting and a public filter need not give a general compiler.
The service in which either every report has an owner or no owners
exist can run all three operations, yet it lacks mixed formats. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats
open Catena.Instructions

universe u v w
variable {K : Kit} {C : Frame.{u,v}} {M : Display C K}

open Ink Dye

theorem light {A : Site} {x : A.owner.val}
    (sole : ∀ y, A.report y = A.report x → y = x) :
    Audit.Geometry.FilterAt noMixed A x := by
  intro D ok f
  let g := Audit.Geometry.constant D x
  refine ⟨_,?_,_,agreed f g⟩
  rcases ok with h|h
  · exact .inl fun v => h v.val
  · right
    intro y
    obtain ⟨z,o⟩ := h y.val
    have e : f.guest y.val = g.guest y.val := of_decide_eq_true y.property
    have u : f.owner z = g.owner z := sole _ ((f.preserves z).trans
      ((congrArg f.guest o).trans e))
    exact ⟨⟨z,decide_eq_true u⟩,Subtype.ext o⟩

theorem mixed_menu (a : Audit.Batch 2) :
    noMixed.has five ∧ Sufficient kit ∧
    Audit.Geometry.FilterAt noMixed five d ∧ ¬ Audit.Geometry.FilterAt noMixed five b ∧
    Audit.Geometry.Fast noMixed a 2 1 ∧ ¬ Elementary (frame noMixed) := by
  have h : noMixed.has five := .inr (fun c =>
    ⟨shown c,by change report (shown c) = c; cases c <;> rfl⟩)
  have k := Audit.Geometry.no_filter a
  refine ⟨h,three_suffice,light ?_,?_,k.1,k.2.2⟩
  · intro y e
    cases y <;> first | rfl | contradiction
  · intro t
    have full := Audit.Geometry.from_filter h (x:=b) (y:=c) (z:=d) rfl
      (fun e => Dye.noConfusion e) (fun e => Ink.noConfusion e) t
    exact without_matching.2.2.2.1 (Audit.Geometry.recovered full)

def Low (M : Display C K) :=
  ∃ Z : C.Obj, Calibrated (layered (M.form Z).val) ∧
    ∃ x y, x ≠ y ∧ (M.form Z).val.report x = (M.form Z).val.report y ∧ Selects M Z x

theorem two_public {A : Site} (h : Calibrated (layered A)) (x : A.owner.val) :
    ∃ z, A.report x ≠ A.report z := by
  obtain ⟨t⟩ := pairOf h false
  let i := spectrum t.demo blank
  let j := spectrum t.demo red
  by_cases e : A.report x = A.report (i.val true)
  · exact ⟨j.val true,fun q => t.distinct
      ((report_section i).symm.trans ((e.symm.trans q).trans (report_section j)))⟩
  · exact ⟨i.val true,e⟩

theorem enough_for_formats (names : M.Covers) (ops : LocalEdits M) :
    Low M ↔ Monitors M := by
  constructor
  · rintro ⟨Z,c,x,y,k,e,t⟩
    obtain ⟨z,v⟩ := two_public c x
    exact (capability names ops).mpr (Audit.Geometry.from_filter (M.form Z).property
      e k v ((selection M names ops Z x).mp t))
  · rintro ⟨Z,_,h,w⟩
    exact ⟨Z,h.1,w⟩

end Catena.Marks
