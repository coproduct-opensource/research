import TestingMenus

/-! If all reports are indistinguishable, exact matching and
    a hidden bit alone are insufficient. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

def still : Kit where
  has X := ∀ u v : X.guest.val, u = v
  blank _ _ := rfl
  join a b _ _ := Prod.ext (a _ _) (b _ _)

theorem without_visible :
    ¬still.has (visible bit) ∧ still.has guestOnly ∧ Private still ∧ Reconcile still ∧
    ¬ Elementary (frame still) := by
  have a : still.has guestOnly := fun _ _ => rfl
  refine ⟨fun h => Bool.noConfusion (h false true),a,
    ⟨secret,fun _ _ => rfl,false,true,Bool.noConfusion,rfl⟩,
    exercise (K:=still) (fun p _ _ _ _ _ => Subtype.ext (p _ _)),?_⟩
  intro h
  obtain ⟨t⟩ := h.truth
  let Z := visible (slots 0)
  let T : Local still := ⟨Z,fun i => Fin.elim0 i⟩
  let G : Local still := ⟨guestOnly,a⟩
  let m := (frame still).forget T
  have mono : Monic (C:=frame still) (A:=T) (B:=(frame still).empty) m :=
    fun r _ _ => Views.ext (fun i => Fin.elim0 (r.owner i)) (fun i => Fin.elim0 (r.guest i))
  obtain ⟨f,w⟩ := t.name (observed m mono)
  obtain ⟨l,_⟩ := (w (T:=G) (model.forget guestOnly)).mp
    (Views.ext (fun i => Fin.elim0 i) (fun _ => t.obj.property _ _))
  exact Fin.elim0 (l.guest ())

theorem above :
    all.has (visible bit) ∧ all.has guestOnly ∧ Private all ∧ Reconcile all ∧
    Elementary (frame all) := by
  have p : Private all := ⟨secret,trivial,false,true,Bool.noConfusion,rfl⟩
  have r : Reconcile all := exercise (fun _ _ _ _ => trivial)
  exact ⟨trivial,trivial,p,r,(two_view (K:=all) trivial).mpr ⟨r,Or.inr p⟩⟩

end Catena.Universal.Views.Formats
