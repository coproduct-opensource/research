import EditClaim

/-! A partially written audit record authorizes no payload access. At every cut containing a payload read or write the entire request is already recoverable and the route is unambiguous. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}
open Access
variable {xs ys : List Access}

def touches : Access → Prop
  | .read .. => True
  | .write i _ => 8 ≤ i ∧ i < 12

def Data (xs : List Access) := ∃ e ∈ xs, touches e

theorem metadata (p : Request) (q : Route) : ¬ Data (reserve p q) := by
  simp [Data,reserve,touches]

theorem written (ok : Permitted m p q) :
    ∀ i, 12 ≤ i → stable i (edit m p q ++ [finish q]) := by
  intro i ge
  exact stable_append.mpr ⟨edit_away ok (.inr ge),
    stable_finish.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 7 < 12) ge))⟩

theorem recovered (ok : Permitted m p q) (writtenAll : reserve p q <+: xs)
    (part : xs <+: changes m p q) : log (applyAll m xs) = p := by
  obtain ⟨tail,rfl⟩ := writtenAll
  rw [changes,List.append_assoc,List.prefix_append_right_inj] at part
  rw [segment,log]
  have eq (i) (ge : 12 ≤ i) := stable_mem (at_cut (written ok i ge) part)
    (applyAll m (reserve p q))
  rw [eq 12 (by decide),eq 13 (by decide),eq 14 (by decide)]
  rfl

theorem journal (part : Cut m p q xs) (changed : Data xs) :
    log (applyAll m xs) = p ∧ claim (applyAll m xs) = code q ∧ Permitted m p q := by
  have h : xs ≠ [] := by
    rintro rfl
    obtain ⟨_,mem,_⟩ := changed
    contradiction
  obtain ⟨ok,pre⟩ := began part h
  have tag : reserve p q <+: changes m p q :=
    (List.prefix_append ..).trans (List.prefix_append ..)
  refine ⟨recovered ok ?_ pre,(charged part h).1,ok⟩
  obtain ⟨e,k,a⟩ := changed
  exact (List.prefix_or_prefix_of_prefix tag pre).resolve_right
    (fun le => metadata p q ⟨e,le.subset k,a⟩)

theorem completed (ok : Permitted m p q) :
    log (after m p q) = p ∧ claim (after m p q) = code q ∧ receipt (after m p q) = code q := by
  refine ⟨?_,?_,sealed ok⟩
  · rw [after,accepted ok]
    exact recovered ok ((List.prefix_append ..).trans (List.prefix_append ..)) List.prefix_rfl
  · exact (charged (m:=m) (p:=p) (q:=q) List.prefix_rfl
      (by rw [accepted ok];intro h;contradiction)).1

theorem sealed_iff (part : Cut m p q xs) (fresh : Fresh m) :
    receipt (applyAll m xs) ≠ 0 ↔
      Permitted m p q ∧ xs = (applyRequest m p q).events := by
  constructor
  · intro h
    have ne : xs ≠ [] := by rintro rfl; exact h fresh.2
    exact ⟨(began part ne).1, Decidable.byContradiction fun less => h (unfinished part less)⟩
  · rintro ⟨ok,rfl⟩
    exact fun e => (supported q).mpr ok.1 ((sealed ok).symm.trans e)

end Catena.Interaction.Storage.Record
