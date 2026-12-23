import MarkFourth

/-! A protocol's own positions must at least be visible to the test
when each input is faithfully returned. Even these calibrated tests
can approve an extra slot if too few marks are available. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {X Y B : Diagram P} {p q : Level P}

def Responsive (F : Transfer B X Y) :=
  ∀ q, Distinguishes F q ∧ Matters F q

def Calibrated (B : Diagram P) := ∀ X : Diagram P, Responsive (wires (B:=B) (skip X))

theorem calibrated (a : Basis B) : Calibrated B := by
  intro X q
  exact ⟨(no_copy _ (a q)).mpr (fun _ _ e => e),
    (no_loss _ (a q)).mpr (fun x => ⟨x,rfl⟩)⟩

theorem named (p : Level P) {a b : Ink} (eq : branch p p a = branch p p b) : a = b := by
  have h := congrArg (fun x : (labelsAt p p).val => x.val) eq
  change (branch p p a).val = (branch p p b).val at h
  rwa [branch_here,branch_here] at h

theorem mixed (ok : Calibrated B) (p : Level P) (c : Ink) :
    ∃ d : Map (branches p) B, response d p (old p p c) ≠ response d p (added p) := by
  obtain ⟨d,ne⟩ := (ok (branches p) p).1 (branch p p blank) (branch p p red)
    (fun eq => absurd (named p eq) (by decide))
  let g := through (relabel p (against c)) d
  have v : marks g = fun j => marks d (against c j) := by
    funext j
    exact congrArg (d.read p) (relabel_p p _ j)
  refine ⟨g,?_⟩
  rw [on_old,on_new]
  change marks g c ≠ majority (marks g)
  rw [v,two_outvote]
  change marks d (against c c) ≠ _
  rw [show against c c = blank from by simp [against]]
  exact ne

theorem keeps (ok : Calibrated B) (p q : Level P) : Matters (fourth B p) q := by
  intro x
  obtain ⟨d,e,y,only,ne⟩ := (ok (branches p) q).2 x
  refine ⟨d,e,old p q y.val,only,?_⟩
  intro eq
  have right (g : Map (branches p) B) :
      response g q (old p q y.val) = g.read q y :=
    (on_old g q y.val).trans (congrArg (g.read q) (branch_label p q y))
  exact ne ((right d).symm.trans (eq.trans (right e)))

theorem convincing (ok : Calibrated B) (p : Level P) : Responsive (fourth B p) := by
  intro q
  refine ⟨?_,keeps ok p q⟩
  intro y z ne
  change ∃ d, response d q y ≠ response d q z
  rcases cases_plus y with ⟨a,rfl⟩ | ⟨rfl,rfl⟩
  · rcases cases_plus z with ⟨b,rfl⟩ | ⟨rfl,rfl⟩
    · have k : branch p q a ≠ branch p q b :=
        fun e => ne (Subtype.ext (congrArg (fun c : (labelsAt p q).val => some c.val) e))
      obtain ⟨d,u⟩ := (ok (branches p) q).1 _ _ k
      exact ⟨d,by rw [on_old,on_old]; exact u⟩
    · exact mixed ok p a
  · rcases cases_plus z with ⟨b,rfl⟩ | ⟨_,rfl⟩
    · obtain ⟨d,t⟩ := mixed ok p b
      exact ⟨d,Ne.symm t⟩
    · exact False.elim (ne rfl)

end Catena.Marks
