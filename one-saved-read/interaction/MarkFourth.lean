import MarkExtra

/-! Copy each of the three branches. Add the majority as a fourth
output at p. The three old slots still account for every input. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {B : Diagram P} {p q i j : Level P}

def response (d : Map (branches p) B) (q : Level P) (z : (plus p q).val) : Row B q :=
  match t : z.val with
  | some c => d.read q (branch p q c)
  | none =>
    have eq : p = q := of_decide_eq_true (show decide (p = q) = true from
      (show accepts p q none = true from t ▸ z.property))
    eq ▸ majority (marks d)

theorem on_old (d : Map (branches p) B) (q : Level P) (c : Ink) :
    response d q (old p q c) = d.read q (branch p q c) := by
  change d.read q (branch p q (branch p q c).val) = _
  exact congrArg (d.read q) (branch_label p q _)

theorem on_new (d : Map (branches p) B) :
    response d p (added p) = majority (marks d) := rfl

theorem same_lower (d : Map (branches p) B) (h : P.sees i p) (e : p ≠ i) :
    B.cut h (majority (marks d)) = d.read i (branch p i blank) := by
  have all (c : Ink) : B.cut h (marks d c) = d.read i (branch p i blank) := by
    exact ((spectrum d c).restrict h).trans (invisible d i (fun k => e (P.antisymm k h)) c blank)
  unfold majority
  split <;> apply all

def fourth (B : Diagram P) (p : Level P) : Transfer B (branches p) (enlarged p) :=
  fun d => {
    read := response d
    agree := by
      intro i j h z
      change B.cut h (response d j z) = response d i (restrictPlus h z)
      rcases cases_plus z with ⟨c,rfl⟩ | ⟨rfl,rfl⟩
      · rw [on_old,old_cut,on_old]
        exact (spectrum d c).restrict h
      · by_cases u : p = i
        · subst i; exact (B.stay _ _).trans
            (congrArg (response d p) ((enlarged p).stay p (added p)).symm)
        · rw [on_new,extra_cut _ u,on_old]
          exact same_lower d h u
  }

theorem also_four {r : Map B B} (vote : Commutes (ballot B p) r) :
    Commutes (fourth B p) r := by
  intro d
  apply same
  intro i z
  change response (through d r) i z = r.read i (response d i z)
  rcases cases_plus z with ⟨c,rfl⟩ | ⟨rfl,rfl⟩
  · rw [on_old,on_old]; rfl
  · rw [on_new,on_new]
    rw [← cast_vote,← cast_vote]
    exact congrArg (fun x : Map (request p) B => x.read p (asked p)) (vote d)

end Catena.Marks
