import ReviewRefine

/-! Two sharp boundaries. A report with no owner can spoil transfer
    without saving a probe. Naming every position saves the largest
    possible number while breaking exact reuse. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

variable {n : Nat}

def ghost : Change aFirst aFirst := ⟨fun _ => 0,fun _ => rfl⟩

theorem ghost_control :
    (∀ i, (aFirst i).length = 2) ∧
      ¬ ghost.Live ∧ ¬ Lifts ghost.map := by
  have none (i : Fin 2) : handle aFirst i ≠ 1 := by intro t; exact (by decide : (0:Fin 2) ≠ 1) t
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro h
    obtain ⟨i,t⟩ := h 1 0 rfl
    exact none i t
  · intro h
    have e := (detects ghost (plain 2)).mp h (1:Fin 2) (0:Fin 2)
    exact none 0 ((audience (plain 2) aFirst 1 0).mp
      (e.trans ((audience (plain 2) aFirst 0 0).mpr rfl)))

def reveal (n : Nat) : Change (indexed n) (blind n) :=
  ⟨handle (blind n),fun _ => rfl⟩

theorem reveal_live (n : Nat) : (reveal n).Live := fun z _ _ => ⟨z,rfl⟩

theorem index_saves (a : Batch n) (v : 1 < n) :
    (¬ Reuses (reveal n).map (failed a)) ∧
    (∀ p, (indexed n p).length = 1 ∧ (blind n p).length = n) ∧
    (∀ (d : Desk n), Correct a d → Opaque d →
      ∀ p xs y, d.run (p,true) xs y → (indexed n p).length < xs.length) := by
  refine ⟨?_,fun _ => ⟨rfl,List.length_finRange⟩,?_⟩
  · intro e
    have k := (size_test _ (reveal_live n) (index_form n) (blind_form n)).mp
      ((detects _ a).mpr e) ⟨1,v⟩
    exact Nat.ne_of_lt v (k.trans List.length_finRange)
  · intro d h m p xs y x
    exact Nat.lt_of_lt_of_le v (hard h m x).1

/-- The label is a weakening of the issuer's original view. A
    successful change may refine a schedule, never add an obligation. -/
theorem no_new_tests {s t : Plan n} (x : Form s) (y : Form t)
    (f : Change s t) (i : Fin n) :
    (tape s (i,true)).length ≤ (tape t (i,true)).length := by
  simp only [tape,yes]
  exact count_subset (x.once i) (contained f x y i)

end Catena.Audit.Geometry
