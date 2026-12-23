import EditEvidence

/-! The authoritative output contract describes both final arrays without referring to the sequence of stores. Even the inactive private word is preserved on a short copy. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}
open Access
variable {xs ys : List Access}

def expectedShared (m : Memory) (p : Request) (q : Route) (i : Fin 2) :=
  if q = .share ∧ i.val = p.index.toNat then p.value else shared m i

def expectedPrivate (m : Memory) (p : Request) (q : Route) (i : Fin 2) :=
  if q = .copy ∧ i.val < (extent m).toNat then
    if i.val = p.index.toNat then p.value else shared m i
  else separate m i

def CorrectData (m : Memory) (p : Request) (q : Route) (result : Memory) :=
  shared result = expectedShared m p q ∧ separate result = expectedPrivate m p q

theorem slots (i : Fin 2) : i = 0 ∨ i = 1 :=
  (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ i.isLt)).imp
    (fun h => Fin.ext h) (fun h => Fin.ext h)

theorem final_data (h : Permitted m p q) : CorrectData m p q (after m p q) := by
  rw [after,accepted h]
  have lawful := range h.2.2.1
  cases q with
  | refuse => exact False.elim (h.1 rfl)
  | share | copy =>
    rcases lawful with ⟨size,atIndex⟩|⟨size,atIndex⟩|⟨size,atIndex⟩ <;>
      constructor <;> funext r <;> rcases slots r with rfl|rfl <;>
      simp only [allowed,changes,edit,duplicate,replacement,expectedShared,expectedPrivate,size,atIndex] <;>
      rfl

theorem original_unchanged (q : Route) (h : q ≠ .share) (p : Request) (m : Memory) :
    shared (after m p q) = shared m := by
  cases e : perform (offer m p) q with
  | false =>
    rw [denied_memory (fun x => Bool.noConfusion (e.symm.trans (offer_iff.mpr x)))]
  | true =>
    rw [(final_data (offer_iff.mp e)).1]
    funext i
    exact ite_eq_right (fun k => h k.1)

theorem private_unchanged (q : Route) (h : q ≠ .copy) (p : Request) (m : Memory) :
    separate (after m p q) = separate m := by
  cases e : perform (offer m p) q with
  | false =>
    rw [denied_memory (fun x => Bool.noConfusion (e.symm.trans (offer_iff.mpr x)))]
  | true =>
    rw [(final_data (offer_iff.mp e)).2]
    funext i
    exact ite_eq_right (fun k => h k.1)

end Catena.Interaction.Storage.Record
