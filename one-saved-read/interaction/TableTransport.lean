import TableMachine

/-! Bind a matching request to the names a service actually
    offers. Neither direction selects an inverse for all names at
    once. Public rows without an owner travel independently. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


variable {D X : Site}

theorem reverse_owner (i : Iso (C:=model) A B) (x : B.owner.val) :
    i.to.owner (i.back.owner x) = x :=
  congrArg (fun f : Move B B => f.owner x) i.returnTrip

theorem reverse_guest (i : Iso (C:=model) A B) (x : B.guest.val) :
    i.to.guest (i.back.guest x) = x :=
  congrArg (fun f : Move B B => f.guest x) i.returnTrip

theorem inject (i : Iso (C:=model) A B) : Monic (C:=model) i.to :=
  fun _ _ h => Comparison.cancel_right i h

theorem named_log {f g : Move A B} {m : Move D A}
    (i : Iso (C:=model) X D) (h : Log f g m) :
    Log f g (model.comp i.to m) where
  privateKey := h.privateKey.comp (private_mono _ (inject i))
  publicKey := h.publicKey.comp (public_mono _ (inject i))
  owners x := by
    rw [← h.owners]
    refine ⟨fun ⟨a,e⟩ => ⟨i.to.owner a,e⟩,?_⟩
    rintro ⟨b,rfl⟩
    exact ⟨i.back.owner b,congrArg m.owner (reverse_owner i b)⟩
  guests x := by
    rw [← h.guests]
    refine ⟨fun ⟨a,e⟩ => ⟨i.to.guest a,e⟩,?_⟩
    rintro ⟨b,rfl⟩
    exact ⟨i.back.guest b,congrArg m.guest (reverse_guest i b)⟩

theorem original_log (i : Iso (C:=model) X A) (f g : Move A B)
    {m : Move D X} (h : Log (model.comp i.to f) (model.comp i.to g) m) :
    Log f g (model.comp m i.to) where
  privateKey := (private_mono _ (inject i)).comp h.privateKey
  publicKey := (public_mono _ (inject i)).comp h.publicKey
  owners x := by
    constructor
    · rintro ⟨b,rfl⟩
      exact (h.owners _).mp ⟨b,rfl⟩
    · intro e
      have w : f.owner (i.to.owner (i.back.owner x)) = g.owner (i.to.owner (i.back.owner x)) :=
        by rw [reverse_owner,e]
      obtain ⟨d,r⟩ := (h.owners (i.back.owner x)).mpr w
      exact ⟨d,(congrArg i.to.owner r).trans (reverse_owner i x)⟩
  guests x := by
    constructor
    · rintro ⟨b,rfl⟩
      exact (h.guests _).mp ⟨b,rfl⟩
    · intro e
      have w : f.guest (i.to.guest (i.back.guest x)) = g.guest (i.to.guest (i.back.guest x)) :=
        by rw [reverse_guest,e]
      obtain ⟨d,r⟩ := (h.guests (i.back.guest x)).mpr w
      exact ⟨d,(congrArg i.to.guest r).trans (reverse_guest i x)⟩

end Catena.Instructions
