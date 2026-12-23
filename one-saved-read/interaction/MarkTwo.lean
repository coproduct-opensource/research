import MarkLayers

/-! The exact threshold in a pair of views. Empty reports are allowed.
Only reports of actual private marks count towards the public test. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal.Views

def Public (A : Site) :=
  ∃ u : Ink → A.owner.val, Function.Injective (fun i => A.report (u i))

def Private (A : Site) :=
  ∃ u : Ink → A.owner.val, Function.Injective u ∧ ∀ i j, A.report (u i) = A.report (u j)

def sectionAt (A : Site) (x : A.owner.val) : ∀ b : Bool, Row (layered A) b
  | false => A.report x
  | true => x

def pairSection (A : Site) (x : A.owner.val) : Section (layered A) where
  val := sectionAt A x
  restrict := by
    intro i j h
    cases i <;> cases j <;> first
      | rfl
      | exact False.elim (Bool.noConfusion (h rfl))

theorem report_section {A : Site} (s : Section (layered A)) :
    A.report (s.val true) = s.val false :=
  s.restrict (i:=false) (j:=true) (fun _ => rfl)

def publicSet (A : Site) (u : Ink → A.owner.val)
    (inj : Function.Injective fun i => A.report (u i)) :
    Triple (layered A) false where
  arms i := pairSection A (u i)
  separate := inj
  shared := fun _ h => False.elim (h fun k => False.elim (Bool.noConfusion k))

def privateSet (A : Site) (u : Ink → A.owner.val)
    (inj : Function.Injective u) (hide : ∀ i j, A.report (u i) = A.report (u j)) :
    Triple (layered A) true where
  arms i := pairSection A (u i)
  separate := inj
  shared := by
    intro q h
    cases q with
    | false => exact hide
    | true => exact False.elim (h (layers.self _))

theorem layers_iff (A : Site) : Rich (layered A) ↔ Public A ∧ Private A := by
  constructor
  · intro s
    obtain ⟨a⟩ := s false
    obtain ⟨b⟩ := s true
    refine ⟨⟨fun c => (a.arms c).val true,?_⟩,
      ⟨fun c => (b.arms c).val true,b.separate,?_⟩⟩
    · intro i j e
      exact a.separate ((report_section (a.arms i)).symm.trans
        (e.trans (report_section (a.arms j))))
    · intro i j
      exact (report_section (b.arms i)).trans
        ((b.shared false (fun k => Bool.noConfusion (k rfl)) i j).trans
        (report_section (b.arms j)).symm)
  · rintro ⟨⟨x,h⟩,⟨y,w,e⟩⟩ p
    cases p with
    | false => exact ⟨publicSet A x h⟩
    | true => exact ⟨privateSet A y w e⟩

theorem two_levels (A : Site) :
    (∃ R : Tests (layered A), Sufficient R) ↔ Public A ∧ Private A :=
  (sharp_tests _).trans (layers_iff _)

theorem at_least (A : Site) {R : Tests (layered A)} (h : Sufficient R) :
    (∃ x : List A.owner.val, x.length = 5 ∧ x.Nodup) ∧
    (∃ y : List A.guest.val, y.length = 3 ∧ y.Nodup) := by
  have r : Codense (layered A) := (criterion _).mpr (code h)
  exact ⟨cost r true,cost r false⟩

end Catena.Marks
