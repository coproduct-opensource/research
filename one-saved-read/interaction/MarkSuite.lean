import MarkCharacter

/-! Checking all endomorphisms can be expensive. One binary
recoding per distinct mark at each level suffices. Each law is
quantified over all compatible input markings. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B X Y : Diagram P} {F : Transfer B X Y}
variable {R : Tests B}

def singletonTests (a : Basis B) : Tests B :=
  (rows P.points).flatMap fun p => (rows (B.cells p)).map fun b => paint (a p) (tint b)

theorem singletons (a : Basis B) :
    Pass (singletonTests a) F ↔ Checks a F := by
  constructor
  · exact fun h p b => h _ (List.mem_flatMap.mpr
      ⟨p,listed _ _,List.mem_map.mpr ⟨b,listed _ _,rfl⟩⟩)
  · intro h r m
    obtain ⟨p,_,w⟩ := List.mem_flatMap.mp m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp w
    exact h _ _

theorem laws (a : Basis B) : Sufficient (singletonTests a) :=
  (test_character _).mpr fun _ h => recover a _ ((enough a _).mp ((singletons _).mp h))

theorem test_count (a : Basis B) :
    (singletonTests a).length = ((rows P.points).map (units B)).sum := by
  simp [singletonTests]
  rfl

theorem simulate (ok : Sufficient R) (F : Transfer B X Y) : Pass R F ↔ Uniform F := by
  constructor
  · intro t
    obtain ⟨f,rfl,_⟩ := (test_character R).mp ok F t
    exact stable f
  · exact fun t r _ => t r

theorem code (ok : Sufficient R) : Rich B :=
  (sharp_tests B).mp ⟨R,ok⟩

theorem chain {r s : Map B B} (k : Commutes F r) (l : Commutes F s) :
    Commutes F (through r s) := by
  intro d
  exact (l (through d r)).trans (congrArg (fun f => through f s) (k d))

/-- At the threshold every implementation has the same answers as
the reconstructed map and vice versa, including off the charged path. -/
theorem readout (ok : Sufficient R) (t : Pass R F) :
    ∃ f : Map Y X, F = wires f ∧
      (∀ g, F = wires g → f = g) ∧
      (∀ p, (Distinguishes F p ↔ Contracts F p) ∧
        (Matters F p ↔ Retains F p) ∧
        (Distinguishes F p ∧ Matters F p ↔ Conserves F p)) ∧
      (∀ (rule : Rule X Y) [∀ p y x, Decidable (rule p y x)],
        Local F rule ↔ Approved f rule) := by
  obtain ⟨f,rfl,u⟩ := (test_character R).mp ok F t
  let a := furnish (code ok)
  exact ⟨f,rfl,u,accounting a _ (stable _),fun rule _ => only_grants f a rule⟩

end Catena.Marks
