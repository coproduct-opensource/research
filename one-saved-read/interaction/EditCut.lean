import EditCore

/-! Interrupt after any number of instructions. If execution reaches a return, the interrupted access history is a prefix of the same execution's history. No new premise requires the interrupted worker to arrive at a particular label. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record.Arm

open Tape
variable {m : Memory} {p : Request} {raw : Word} {s : Core}
variable {ops : List Op} {k n : Nat} {result : Output}

theorem stay (l : List Access) : l <+: l := List.prefix_rfl

theorem load_prefix (m : Memory) (s : Core) (t i : Nat) :
    s.events <+: (load m s t i).events := List.prefix_append ..

theorem store_prefix (s : Core) (t i : Nat) :
    s.events <+: (store s t i).events := List.prefix_append ..

theorem advances (h : run m n ops s = some result) :
    s.events <+: result.events := by
  induction n generalizing s ops with
  | zero => contradiction
  | succ n ih =>
    cases ops with
    | nil => contradiction
    | cons op rest =>
      cases op <;> simp only [run,step,Function.comp_apply,Option.some.injEq] at h
      all_goals try split at h
      all_goals first
        | contradiction
        | exact (load_prefix ..).trans (ih h)
        | exact (store_prefix ..).trans (ih h)
        | have ok := ih h;exact ok
        | rw [← h];exact stay _

theorem prefixes (h : run m n ops s = some result) (k : Nat) :
    ∃ xs, sample m k ops s = some xs ∧ xs <+: result.events := by
  induction n generalizing s ops k with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => exact ⟨_,rfl,advances h⟩
    | succ k =>
      cases ops with
      | nil => contradiction
      | cons op rest =>
        cases op <;> simp only [run,sample,step,Function.comp_apply,Option.some.injEq] at *
        all_goals try split <;> rename_i e <;> simp only [e,ite_true] at h
        all_goals first
          | contradiction
          | exact ih h k
          | exact ih k h
          | subst result;exact ⟨_,rfl,stay _⟩

end Catena.Interaction.Storage.Record.Arm
