import ReviewPrice

/-! Finite search. Enumerate words up to the slot count. Complete a
    partial table by filling one previously unassigned class at a time. -/
namespace Catena.Audit

variable {n : Nat}

theorem count_subset {X : Type} {xs ys : List X} (d : xs.Nodup) (s : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (s List.mem_cons_self)
    subst ys
    obtain ⟨na,k⟩ := List.nodup_cons.mp d
    have sub : xs ⊆ l ++ r := by
      intro i h
      rcases List.mem_append.mp (s (List.mem_cons_of_mem a h)) with v|v
      · exact List.mem_append.mpr (.inl v)
      · exact List.mem_append.mpr (.inr ((List.mem_cons.mp v).resolve_left
          fun f => na (f ▸ h)))
    rw [List.length_append,List.length_cons,List.length_cons,Nat.add_succ]
    have v := ih k sub
    rw [List.length_append] at v
    exact Nat.succ_le_succ v

def words (n : Nat) : Nat → List (Tape n)
  | 0 => [[]]
  | k+1 =>
    [] :: (words n k).flatMap fun xs =>
      ((List.finRange n).filter fun i => !(present i xs)).map fun i => i :: xs

theorem generated {xs : Tape n} (d : xs.Nodup) {k : Nat} (h : xs.length ≤ k) :
    xs ∈ words n k := by
  induction xs generalizing k with
  | nil => cases k <;> exact List.mem_cons_self
  | cons i xs ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ k =>
      obtain ⟨m,t⟩ := List.nodup_cons.mp d
      exact .tail _ (List.mem_flatMap.mpr ⟨_,ih t (Nat.le_of_succ_le_succ h),
        List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,
          by simp [Bool.eq_false_iff,present_iff,m]⟩,rfl⟩⟩)

theorem enough {xs : Tape n} (d : xs.Nodup) : xs ∈ words n n := by
  have k := count_subset (ys:=List.finRange n) d (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at k
  exact generated d k

def fresh (s : Plan n) (j : Fin n) := decide (s j = [])
def write (u : Plan n) (xs : Tape n) : Plan n :=
  fun j => if present j xs then xs else u j

def extend (u : Plan n) (i : Fin n) : List (Plan n) :=
  if fresh u i then
    ((words n n).filter fun xs => present i xs && xs.all (fresh u)).map (write u)
  else [u]

def tables : Tape n → List (Plan n)
  | [] => [fun _ => []]
  | i :: xs => (tables xs).flatMap fun u => extend u i

def Piece (s u : Plan n) :=
  ∀ j, u j = [] ∨ (u j = s j ∧ ∀ k ∈ s j, u k = s k)

theorem progress {s : Plan n} (h : Form s) (xs : Tape n) :
    ∃ u ∈ tables xs, Piece s u ∧ ∀ j ∈ xs, u j = s j := by
  induction xs with
  | nil => exact ⟨_,.head _,fun _ => .inl rfl,fun _ f => (List.not_mem_nil f).elim⟩
  | cons i xs ih =>
    obtain ⟨u,k,a,b⟩ := ih
    by_cases e : u i = []
    · have empty (j : Fin n) (v : j ∈ s i) : u j = [] := by
        rcases a j with t|⟨_,t⟩
        · exact t
        · have f := t i ((h.exactClass _ _).mpr ((h.exactClass _ _).mp v).symm)
          have c : i ∈ s i := (h.exactClass i i).mpr rfl
          rw [← f,e] at c
          contradiction
      let r := write u (s i)
      have ok (j : Fin n) (v : j ∈ s i) : r j = s j := by
        simpa [r,write,present_iff.mpr v] using (h.exactClass _ _).mp v
      have old (j : Fin n) (v : u j = s j) : r j = s j := by
        unfold r write
        split
        · exact (h.exactClass _ _).mp (present_iff.mp (by assumption))
        · exact v
      have t : r ∈ extend u i := by
        rw [extend,ite_eq_left (show fresh u i = true from decide_eq_true e)]
        exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨enough (h.once i),
          Bool.and_eq_true_iff.mpr ⟨present_iff.mpr ((h.exactClass i i).mpr rfl),
            List.all_eq_true.mpr fun j v => decide_eq_true (empty j v)⟩⟩,rfl⟩
      refine ⟨r,List.mem_flatMap.mpr ⟨u,k,t⟩,?_,?_⟩
      · intro j
        cases f : present j (s i) with
        | true =>
          have v := present_iff.mp f
          exact .inr ⟨ok j v,by rw [← (h.exactClass _ _).mp v]; exact ok⟩
        | false =>
          rcases a j with z|⟨l,g⟩
          · exact .inl (by simp [r,write,f,z])
          · exact .inr ⟨old _ l,fun k m => old _ (g k m)⟩
      · intro j v
        rcases List.mem_cons.mp v with rfl|v
        · exact ok _ ((h.exactClass _ _).mpr rfl)
        · exact old _ (b j v)
    · have t : u ∈ extend u i := by simp [extend,fresh,e]
      refine ⟨u,List.mem_flatMap.mpr ⟨u,k,t⟩,a,?_⟩
      intro j v
      rcases List.mem_cons.mp v with rfl|v
      · exact ((a j).resolve_left e).1
      · exact b j v

theorem searched {s : Plan n} (h : Form s) : s ∈ tables (List.finRange n) := by
  obtain ⟨u,k,_,b⟩ := progress h (List.finRange n)
  exact (funext fun j => b j (List.mem_finRange _)) ▸ k

end Catena.Audit
