import TableBarrier

/-! One sample works in all four models. Two independently named
    reviews give two inhabited reports, two vacant reports and a
    privately distinguishable pair over the same report. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions.Models

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {k : Key}


open Audit.Geometry

def joined := Views.pair (file Audit.aFirst) (file (Audit.indexed 2))

def exampleData : Sample joined where
  i := (((0 : Fin 2),true),((0 : Fin 2),true))
  j := (((0 : Fin 2),true),((1 : Fin 2),true))
  r := (((0 : Fin 2),false),((0 : Fin 2),true))
  same := rfl
  apart := by
    intro e
    exact Bool.noConfusion (congrArg (fun x : joined.owner.val => x.1.2) e)
  diff := by
    intro e
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun p : joined.guest.val => p.2) e)
  a := ((1 : Fin 2),(0 : Fin 2))
  b := ((1 : Fin 2),(1 : Fin 2))
  left := fun _ e => (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun p : joined.guest.val => p.1) e)
  right := fun _ e => (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun p : joined.guest.val => p.1) e)
  separate := fun e => (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun p : joined.guest.val => p.2) e)

theorem not_total (k : Key) : ¬ Total (service k) := by
  intro t
  obtain ⟨p,e⟩ := t (marked joined) (plain joined) (model.ident joined)
  have eq : Arrow.val p = model.ident joined := e
  exact impossible exampleData p (by erw [eq]; exact ident_monic (C:=model) _)

theorem deleted (k i : Key) : Allows (service k) i ↔ k ≠ i := by
  refine ⟨fun h e => ?_,remaining k i⟩
  subst i
  apply not_total k
  apply (local_iff _).mp
  intro j
  by_cases u : k = j
  · exact u ▸ h
  · exact remaining k j u

theorem no_semantics (k : Key) : ¬ Elementary (frameFor k) :=
  fun h => no_classifier exampleData k h.truth

theorem no_adapter (k : Key) : ¬ Nonempty (Machine (service k)) :=
  fun ⟨m⟩ => not_total k ((local_iff _).mp (supplies m))

end Catena.Instructions.Models
