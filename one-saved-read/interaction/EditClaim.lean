import EditFrame

/-! Any nonempty memory prefix has already consumed the credit. An incomplete edit leaves no completion receipt. Resubmission can neither spend nor complete that claim. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}
open Access
variable {xs ys : List Access}

def Cut (m : Memory) (p : Request) (q : Route) (xs : List Access) :=
  xs <+: (applyRequest m p q).events

theorem began (part : Cut m p q xs) (h : xs ≠ []) :
    Permitted m p q ∧ xs <+: changes m p q := by
  unfold Cut applyRequest at part
  split at part
  · rename_i t
    exact ⟨offer_iff.mp t,part⟩
  · exact False.elim (h (List.prefix_nil.mp part))

theorem charged (part : Cut m p q xs) (h : xs ≠ []) :
    claim (applyAll m xs) = code q ∧ claim (applyAll m xs) ≠ 0 := by
  obtain ⟨ok,pre⟩ := began part h
  let rest := [write 12 p.generation,write 13 p.index,write 14 p.value] ++
    edit m p q ++ [finish q]
  change xs <+: write 6 (code q) :: rest at pre
  obtain ⟨tail,rfl,k⟩ := (List.prefix_cons_iff.mp pre).resolve_left h
  have stableRest : stable 6 rest := by
    unfold rest
    rw [stable_append,stable_append]
    exact ⟨⟨by simp [stable,Mutates],edit_away ok (.inl (by decide))⟩,
      stable_finish.mpr (by decide)⟩
  have eq : applyAll (put m 6 (code q)) tail 6 = code q :=
    (stable_mem (at_cut stableRest k) _).trans at_slot
  exact ⟨eq,fun e => (supported q).mpr ok.1 (eq.symm.trans e)⟩

theorem blocked_retry (part : Cut m p q xs) (h : xs ≠ []) (r : Request) (w : Route) :
    applyRequest (applyAll m xs) r w = reject :=
  late (charged part h).2

theorem pending_prefix {e : Access} (part : xs <+: ys ++ [e]) (less : xs ≠ ys ++ [e]) :
    xs <+: ys := by
  have small := Nat.lt_of_le_of_ne part.length_le (fun e => less (part.eq_of_length e))
  rw [List.length_append,List.length_singleton,Nat.lt_add_one_iff] at small
  exact (List.prefix_or_prefix_of_prefix part (List.prefix_append ..)).elim id
    (fun p => (p.eq_of_length_le small) ▸ List.prefix_rfl)

theorem unfinished (part : Cut m p q xs) (less : xs ≠ (applyRequest m p q).events) :
    receipt (applyAll m xs) = 0 := by
  unfold Cut applyRequest at *
  split at part
  · rename_i h
    have ok := offer_iff.mp h
    have stableRest : stable 7 (reserve p q ++ edit m p q) :=
      stable_append.mpr ⟨stable_reserve.mpr (by decide),edit_away ok (.inl (by decide))⟩
    rw [ite_eq_left h] at less
    have pre : xs <+: reserve p q ++ edit m p q := pending_prefix (e:=finish q) part less
    exact (stable_mem (at_cut stableRest pre) _).trans ok.2.1.2
  · rename_i h
    rw [ite_eq_right h] at less
    exact False.elim (less (List.prefix_nil.mp part))

theorem sealed (h : Permitted m p q) : receipt (after m p q) = code q := by
  rw [after,accepted h]
  change applyAll _ (_ ++ [finish q]) 7 = _
  rw [segment]
  rfl

end Catena.Interaction.Storage.Record
