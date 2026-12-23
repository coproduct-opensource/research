import FilterAbsence

/-! Drop only the ability to store independent replies together.
    At most two public values suffice for a fast recorded review and
    every equality filter. They cannot store two public bits. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats

def Small (A : Site) := ∃ name : A.guest.val → Bool, Function.Injective name

theorem small_records {A B : Site} (t : Small A) (f g : Move A B) :
    ∃ D, Small D ∧ ∃ m : Move D A, Log f g m := by
  obtain ⟨name,h⟩ := t
  exact ⟨accepted (agreeing f g),⟨fun x => name x.val,
    fun _ _ e => Subtype.ext (h e)⟩,_,agreed f g⟩

theorem small_enough (a : Batch 2) :
    Small Views.unit ∧ Correct a oneCall ∧ Channels oneCall 2 ∧ Bounded oneCall 1 ∧
    ∃ H, Small H ∧ ∃ l : Ledger oneCall H, ∃ i : Fin 2,
    ∀ A, Small A → ∀ f : Move A H, ∃ D, Small D ∧
      ∃ m : Move D A, Log f (constant A (l.save (i,true))) m := by
  let label (i : Fin 2) := decide (i = 0)
  have m : ∀ i j : Fin 2, label i = label j → i = j := by unfold label; decide
  obtain ⟨r,v,t⟩ := indexed_ok a
  exact ⟨⟨fun _ => true,fun _ _ _ => rfl⟩,r,v,t,_,⟨label,fun i j => m i j⟩,
    original,0,fun _ k f => small_records k f _⟩

theorem missing_product {A : Site} (m : Small A)
    (first second : A.guest.val → Bool) :
    ¬ ∀ x y : Bool, ∃ z, first z = x ∧ second z = y := by
  obtain ⟨tag,h⟩ := m
  intro p
  obtain ⟨a,j,_⟩ := p false false
  obtain ⟨b,k,x⟩ := p true false
  obtain ⟨c,l,y⟩ := p true true
  have three : ∀ u v w : Bool, u = v ∨ u = w ∨ v = w := by decide
  rcases three (tag a) (tag b) (tag c) with e|e|e
  · exact Bool.noConfusion (j.symm.trans ((congrArg first (h e)).trans k))
  · exact Bool.noConfusion (j.symm.trans ((congrArg first (h e)).trans l))
  · exact Bool.noConfusion (x.symm.trans ((congrArg second (h e)).trans y))

end Catena.Audit.Geometry
