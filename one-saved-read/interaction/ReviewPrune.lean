import ReviewCode

/-! Filter a possible success in order. Keep only live candidates
    and their first occurrence. Refusals need a prefix of this list. -/
namespace Catena.Audit

variable {n : Nat}

def without (keep : Fin n → Bool) (i j : Fin n) := keep j && decide (j ≠ i)

def prune (keep : Fin n → Bool) : Tape n → Tape n
  | [] => []
  | i :: xs => if keep i then i :: prune (without keep i) xs else prune keep xs

theorem pruned (keep : Fin n → Bool) (xs : Tape n) :
    (prune keep xs).Sublist xs := by
  induction xs generalizing keep with
  | nil => exact .slnil
  | cons i xs ih =>
    rw [prune]
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

theorem retained (keep : Fin n → Bool) (xs : Tape n) (j : Fin n) :
    j ∈ prune keep xs ↔ keep j = true ∧ j ∈ xs := by
  induction xs generalizing keep with
  | nil => simp [prune]
  | cons i xs ih =>
    by_cases e : j = i
    · subst j
      cases k : keep i <;> simp [prune,k,ih]
    · cases k : keep i <;> simp [prune,k,ih,e,without]

theorem unique (keep : Fin n → Bool) (xs : Tape n) : (prune keep xs).Nodup := by
  induction xs generalizing keep with
  | nil => exact .nil
  | cons i xs ih =>
    rw [prune]
    split
    · exact List.nodup_cons.mpr ⟨by simp [retained,without],ih _⟩
    · exact ih _

theorem shorter_failure (p : Fin n) {keep : Fin n → Bool} {xs : Tape n}
    (ys zs : Tape n) (k : keep p = true) (m : p ∉ xs) :
    (check (p,false) (prune keep (xs ++ p :: ys))).1.Sublist (xs ++ p :: zs) := by
  induction xs generalizing keep with
  | nil =>
    simp [prune,k,check,walk,bit,code]
  | cons i xs ih =>
    have v : p ≠ i ∧ p ∉ xs := by simpa using m
    rw [List.cons_append,List.cons_append,prune]
    split
    · have t := ih (keep:=without keep i) (by simp [without,k,v.1]) v.2
      have h (us : Tape n) :
          (check (p,false) (i :: us)).1 = i :: (check (p,false) us).1 := by
        simp [check,walk,bit,code,v.1]
      rw [h]
      exact .cons_cons _ t
    · exact .cons _ (ih k v.2)

end Catena.Audit
