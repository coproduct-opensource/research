import Presenter

/-! Initialize without reading a program. The only check concerns
    empty views. At each nonempty view all inputs initially give the
    same value. Catalogues may be empty and may have repeated rows. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


def Ready (A B : Site) :=
  (∀ _ : A.owner.val, Nonempty B.owner.val) ∧
  (∀ _ : A.guest.val, Nonempty B.guest.val)

theorem ready (f : Move A B) : Ready A B :=
  ⟨fun x => ⟨f.owner x⟩,fun y => ⟨f.guest y⟩⟩

theorem exists_head (F : Finite.Catalogue) (h : Nonempty F.val) : F.values ≠ [] := by
  obtain ⟨x⟩ := h
  intro e
  exact List.not_mem_nil (e ▸ F.member x)

def reset (h : Ready A B) : Move A B where
  owner i := B.owner.values.head (exists_head _ (h.1 i))
  guest u := (B.owner.values.head?.map B.report).getD (B.guest.values.head (exists_head _ (h.2 u)))
  preserves i := by rw [List.head?_eq_some_head (exists_head _ (h.1 i))]; rfl

theorem constant (h : Ready A B) :
    (∀ a b, (reset h).owner a = (reset h).owner b) ∧
    ∀ a b, (reset h).guest a = (reset h).guest b :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem support (A B : Site) : Nonempty (Move A B) ↔ Ready A B :=
  ⟨fun ⟨f⟩ => ready f,fun h => ⟨reset h⟩⟩

def first (A : Site) (u : A.guest.val) :=
  A.owner.values.find? fun i => decide (A.report i = u)

theorem origin {u : A.guest.val} {i : A.owner.val} (e : first A u = some i) :
    A.report i = u := of_decide_eq_true (List.find?_some (p:=fun j => decide (A.report j = u)) e)

theorem absent (A : Site) (u : A.guest.val) :
    first A u = none ↔ ∀ i, A.report i ≠ u := by
  rw [first,List.find?_eq_none]
  exact ⟨fun f i e => f i (A.owner.member i) (decide_eq_true e),
    fun f i _ e => f i (of_decide_eq_true e)⟩

end Catena.Instructions
