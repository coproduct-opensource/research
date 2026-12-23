import HiddenState
import SuccessiveViews

/-! The two observer semantics are inequivalent. A record
    without owner values may have two different guest readouts.
    An empty finite set has only one function to each target. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

universe u v
variable {C : Frame.{u,v}}

theorem distinct (F : Comparison.Interpretation C model)
    (G : Comparison.Interpretation C finite) : False := by
  obtain ⟨U,⟨i⟩⟩ := F.represents unit
  obtain ⟨A,⟨j⟩⟩ := F.represents guestOnly
  obtain ⟨B,⟨l⟩⟩ := F.represents (visible bit)
  have absent (x : (G.obj A).val) : False := by
    obtain ⟨p,_⟩ := G.full (X:=U) (Y:=A) (fun _ => x)
    exact Fin.elim0 (j.to.owner ((F.map p).owner (i.back.owner ())))
  let read (b : Bool) := model.comp (model.comp j.to (atGuest (X:=visible bit) b)) l.back
  obtain ⟨f,hf⟩ := F.full (X:=A) (Y:=B) (read false)
  obtain ⟨g,hg⟩ := F.full (X:=A) (Y:=B) (read true)
  have e := G.faithful f g (funext fun x => False.elim (absent x))
  have eq := hf.symm.trans ((congrArg F.map e).trans hg)
  have k := Comparison.cancel_back l (Comparison.cancel_left j
    (f:=model.comp (atGuest (X:=visible bit) false) l.back)
    (g:=model.comp (atGuest (X:=visible bit) true) l.back) eq)
  exact Bool.noConfusion (congrArg (fun r : Move guestOnly (visible bit) => r.guest ()) k)

variable (P : Presenter C K)

include P in
theorem unique_semantics (v : K.has (visible bit)) (j : PortableJoins C) (d : Offline C) :
    (Flat K ∧ Nonempty (Comparison.Interpretation C finite) ∧
      ¬Nonempty (Comparison.Interpretation C model)) ∨
    (Private K ∧ Nonempty (Comparison.Interpretation C model) ∧
      ¬Nonempty (Comparison.Interpretation C finite)) := by
  have h := (Comparison.invariant (present P)).mp (fundamental.mp ⟨j,d⟩)
  rcases classify v h with ⟨a,_,_,⟨f⟩⟩|⟨b,_,_,⟨g⟩⟩
  · let e := Comparison.through (present P) f
    exact Or.inl ⟨a,⟨e⟩,fun ⟨k⟩ => distinct k e⟩
  · let e := Comparison.through (present P) g
    exact Or.inr ⟨b,⟨e⟩,fun ⟨k⟩ => distinct e k⟩

include P in
theorem rich_iff (v : K.has (visible bit)) :
    Nonempty (Comparison.Interpretation C model) ↔ Reconcile K ∧ Private K := by
  constructor
  · rintro ⟨f⟩
    have h := Comparison.elementary f Views.elementary
    obtain ⟨j,d⟩ := fundamental.mpr h
    rcases unique_semantics P v j d with ⟨_,_,n⟩|⟨p,_⟩
    · exact False.elim (n ⟨f⟩)
    · exact ⟨(((requirements P v).2).mp h).1,p⟩
  · rintro ⟨r,p⟩
    exact ⟨Comparison.through (present P) (meaning K (generate v r p))⟩

end Catena.Universal.Views.Formats
