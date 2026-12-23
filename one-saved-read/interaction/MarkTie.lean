import MarkMove

/-! With just one other operation one can adapt the tie rule to
that operation. On all three private colours the rule still agrees
with the majority whenever a value occurs at least twice. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Dye Ink

def settle (r : Op) (x y z : Dye) :=
  if x = z then x else if own r y = own r z then y else x

def chosen (r : Op) (d : Hidden) :=
  settle r (fields d blank) (fields d red) (fields d blue)

theorem core {x y z : Dye} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (u : report x = report y) (v : report x = report z) {t : Dye} (h : report t = blank) :
    t = x ∨ t = y ∨ t = z := by
  have l : report x = blank := large u xy
  have cover (i : Dye) (k : report i = blank) : i ∈ [a,b,c] := by
    cases i <;> first | contradiction | simp
  by_cases m : t ∈ [x,y,z]
  · simpa using m
  have d : [t,x,y,z].Nodup := List.nodup_cons.mpr ⟨m,by simp [xy,xz,yz]⟩
  have sub : [t,x,y,z] ⊆ [a,b,c] := by
    intro el k
    apply cover
    simp at k
    rcases k with rfl | rfl | rfl | rfl
    · exact h
    · exact l
    · exact u.symm.trans l
    · exact v.symm.trans l
  exact False.elim (Nat.not_succ_le_self 3 (length_bound d sub))

theorem next_pair (r : Op) (x y z : Dye)
    (u : report x = report y) (v : report x = report z)
    (a : own r x ≠ own r y) (b : own r x ≠ own r z) (c : own r y ≠ own r z) :
    own r (own r y) ≠ own r (own r z) := by
  have first (t : Dye) (h : report t = blank) :=
    core (fun e => a (congrArg _ e)) (fun e => b (congrArg _ e))
      (fun e => c (congrArg _ e)) u v h
  have k := large (x:=own r x) (y:=own r y) (by rw [reads,reads,u]) a
  have inj (i j : Dye) (p : report i = blank) (q : report j = blank)
      (e : own r i = own r j) : i = j := by
    rcases first i p with rfl | rfl | rfl <;>
      rcases first j q with rfl | rfl | rfl <;>
        first | rfl | contradiction | exact False.elim (a e.symm) |
          exact False.elim (b e.symm) | exact False.elim (c e.symm)
  have i : report (own r y) = blank := by rw [← k,reads,reads,u]
  have j : report (own r z) = blank := by rw [← k,reads,reads,v]
  exact fun e => c (inj _ _ i j e)

theorem settles (r : Op) (x y z : Dye) (u : report x = report y) (v : report x = report z) :
    settle r (own r x) (own r y) (own r z) = own r (settle r x y z) := by
  unfold settle
  by_cases xz : own r x = own r z
  · rw [ite_eq_left xz]
    split
    · rfl
    · split
      · rename_i eq
        exact xz.trans eq.symm
      · rfl
  have d : x ≠ z := fun e => xz (congrArg _ e)
  rw [ite_eq_right xz,ite_eq_right d]
  by_cases k : own r y = own r z
  · rw [ite_eq_left k,ite_eq_left (congrArg (own r) k)]
  rw [ite_eq_right k]
  by_cases e : own r x = own r y
  · split <;> first | exact e.symm | rfl
  · exact ite_eq_right (next_pair r x y z u v e xz k)

end Catena.Marks
