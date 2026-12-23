import MarkKit

/-! In a complete test family some operation must move the
distinguished public mark. Any such move collapses all distinctions
inside each group. A reversible operation cannot do it. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink Dye

variable {P : Levels} {B : Diagram P} {R : Tests B}

def zero (P : Levels) : Diagram P where
  cells _ := slots 0
  cut _ := id
  stay _ _ := rfl
  iter _ _ _ := rfl

theorem fixed_forbidden (ok : Sufficient R) (p : Level P) (b : Row B p) :
    ¬ (∀ r ∈ R, r.read p b = b) := by
  intro fixed
  let F : Transfer B (zero P) (request p) := fun _ => deliver b
  have h : Pass R F := by
    intro r m d
    exact (congrArg (deliver (B:=B) (p:=p)) (fixed r m).symm).trans (via b r).symm
  obtain ⟨f,_⟩ := (test_character R).mp ok _ h
  exact Fin.elim0 (f.read p (asked p))

def own (r : Op) : Dye → Dye := r.read true

def see (r : Op) : Ink → Ink := r.read false

theorem reads (r : Op) (x : Dye) : report (own r x) = see r (report x) :=
  r.agree (p:=false) (q:=true) (fun _ => rfl) x

theorem large {x y : Dye} (eq : report x = report y) (ne : x ≠ y) : report x = blank := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem squashed {r : Op} (m : see r blank ≠ blank) {x y : Dye}
    (h : report x = report y) : own r x = own r y := by
  by_cases e : x = y
  · exact congrArg _ e
  · have same : report (own r x) = report (own r y) := by rw [reads,reads,h]
    by_cases n : own r x = own r y
    · exact n
    · exact False.elim (m (by rw [← large h e,← reads,large same n,large h e]))

theorem fixed {r : Op} (h : Reversible r) : see r blank = blank := by
  by_cases e : see r blank = blank
  · exact e
  obtain ⟨s,inv,_⟩ := h
  have eq := congrArg (own s) (squashed e (x:=a) (y:=b) rfl)
  change own (through r s) a = own (through r s) b at eq
  rw [inv] at eq
  contradiction

abbrev Hidden := Map (branches (P:=layers) true) card

def fields (d : Hidden) : Ink → Dye := marks d

theorem siblings (d : Hidden) (i j : Ink) :
    report (fields d i) = report (fields d j) :=
  (report_section (spectrum d i)).trans ((invisible d false
    (fun h => Bool.noConfusion (h rfl)) i j).trans (report_section (spectrum d j)).symm)

theorem moves {S : Tests card} (ok : Sufficient S) :
    ∃ r ∈ S, see r blank ≠ blank := by
  cases t : S.any (fun r => decide (see r blank ≠ blank)) with
  | true =>
    obtain ⟨r,m,v⟩ := List.any_eq_true.mp t
    exact ⟨r,m,of_decide_eq_true v⟩
  | false =>
    apply False.elim
    apply fixed_forbidden ok false blank
    intro r m
    by_cases h : see r blank = blank
    · exact h
    · exact False.elim (Bool.noConfusion (t.symm.trans
        (List.any_eq_true.mpr ⟨r,m,decide_eq_true h⟩)))

theorem still_votes {r : Op} (m : see r blank ≠ blank) :
    Commutes (ballot card true) r := by
  intro d
  unfold ballot
  refine Eq.trans ?_ (via (p:=true) (majority (marks d)) r).symm
  apply congrArg (deliver (B:=card) (p:=true))
  change majority (fun i => own r (fields d i)) = own r (majority (fields d))
  have redBlue := squashed m (siblings d red blue)
  have redBlank := squashed m (siblings d red blank)
  simp only [majority,ite_eq_left redBlue]
  split
  · rfl
  · exact redBlank

theorem at_least_two {S : Tests card} (ok : Sufficient S) (r : Op) :
    ¬ (∀ t ∈ S, Reversible t ∨ t = r) := by
  intro restrict
  obtain ⟨w,mem,wreck⟩ := moves ok
  have eq := (restrict _ mem).resolve_left (fun h => wreck (fixed h))
  have pass : Pass S (ballot card true) := by
    intro t m
    rcases restrict t m with ⟨s,u,_⟩ | same
    · apply reversible
      intro x y e
      have k := congrArg (s.read true) e
      change (through t s).read true x = (through t s).read true y at k
      rw [u] at k
      exact k
    · exact (same.symm ▸ eq ▸ still_votes wreck)
  obtain ⟨f,h,_⟩ := (test_character S).mp ok _ pass
  exact no_ballot (recover shades) f h

end Catena.Marks
