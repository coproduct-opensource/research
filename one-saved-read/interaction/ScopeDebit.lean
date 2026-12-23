import ScopeMoment

/-! Count physical reservations separately from the edit meter.
    A nonempty cut has exactly one reservation even if copies,
    overwrites or payment evidence remain incomplete. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def strike : Access → Bool
  | .write i _ => decide (i = 6)
  | _ => false

def count (xs : List Access) := (xs.filter strike).length

theorem unspent (e : stable 6 xs) : count xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have k := e a List.mem_cons_self
    have v := ih (fun b h => e b (.tail _ h))
    have n : strike a = false := by
      cases a with
      | read => rfl
      | write i w => exact decide_eq_false (Ne.symm (show 6 ≠ i from k))
    simpa only [count,List.filter_cons,n,Bool.false_eq_true,ite_false] using v

theorem single_debit (h : Cut m p q xs) : count xs = cost xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    obtain ⟨v,g⟩ := began h (by intro e; contradiction)
    let rest := [Access.write 12 p.generation,.write 13 p.index,.write 14 p.value] ++
      edit m p q ++ [finish q]
    change a :: xs <+: Access.write 6 (code q) :: rest at g
    obtain ⟨b,k⟩ := List.cons_prefix_cons.mp g
    have stable_tail : stable 6 rest := stable_append.mpr
      ⟨stable_append.mpr ⟨by simp [stable,Mutates],edit_away v (.inl (by decide))⟩,
        stable_finish.mpr (by decide)⟩
    have r := unspent (at_cut stable_tail k)
    subst a
    exact congrArg Nat.succ r

theorem ledger (h : Cut m p q xs) :
    count xs + remaining (applyAll m xs) = remaining m ∧
    (xs ≠ [] → remaining (applyAll m xs) = 0 ∧
      ∀ o p' q', applyRequest (mask (applyAll m xs) o) p' q' = Record.reject) := by
  rw [single_debit h]
  refine ⟨(conservation h).1,fun k => ?_⟩
  have l := (charged h k).2
  exact ⟨ite_eq_right l,fun _ _ _ => late l⟩

theorem same_cell (x y : Memory) (i : Nat) (e : x i = y i) (as : List Access) :
    applyAll x as i = applyAll y as i := by
  induction as generalizing x y with
  | nil => exact e
  | cons a rest ih =>
    apply ih (applyOne x a) (applyOne y a)
    cases a with
    | read => exact e
    | write j w => simp only [applyOne,put,e]

def project (original held : Memory) (i : Nat) :=
  if i = 4 ∨ i = 5 then original i else held i

theorem logical_memory (o : Offer) (h : Cut m p q xs) :
    project m (applyAll (mask m o) xs) = applyAll m xs := by
  funext i
  unfold project
  split
  · rename_i e
    rcases e with rfl|rfl <;> exact (frame (.inl (by decide)) h).symm
  · rename_i e
    exact same_cell _ _ _ (untouched_by_mask _ _ _ (fun k => e (.inl k)) (fun k => e (.inr k))) _

end Catena.Custody
