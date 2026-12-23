import MarkPeak

/-! Even with all recodings, width three is the first possible
failure. At width two the conclusion needs output separation and
calibration alone in addition to the recoding checks. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {B X Y : Diagram P} {p : Level P}

def AtMostWidth (B : Diagram P) (k : Nat) :=
  ∀ {X Y : Diagram P} (F : Transfer B X Y), Uniform F → Responsive F →
    ∀ p, units X p ≤ k → units Y p ≤ units X p

theorem two_safe (h : Calibrated B) : AtMostWidth B 2 := by
  intro X Y F u s p e
  obtain ⟨t⟩ := pairOf h p
  have k := Nat.le_trans (capacity ((all_iff F).mpr u) (s p).1) (upper t X)
  have l (n : Nat) (b : n ≤ 2) : ceiling n = n := by
    match n with
    | 0 | 1 | 2 => rfl
    | n+3 => exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) b))
  exact Nat.le_trans k (Nat.le_of_eq (l _ e))

theorem three_exact (h : Calibrated B) :
    AtMostWidth B 3 ↔ Codense B := by
  constructor
  · intro b
    apply (criterion B).mpr
    intro p
    by_cases haveOne : Nonempty (Triple B p)
    · exact haveOne
    obtain ⟨u,r,c,m⟩ := mint h p haveOne
    have e := b _ u r p (Nat.le_of_eq c)
    rw [m,c] at e
    exact absurd e (by decide)
  · intro k _ _ F t s p _
    exact ((safety _).mpr k).2 F t s p

theorem gap (h : Calibrated B) (p : Level P) (poor : ¬ Nonempty (Triple B p)) :
    Maximum B p 3 8 ∧ Maximum B p 4 128 ∧ Maximum B p 5 32768 ∧
    Maximum B p 6 2147483648 := by
  have e (n) : Maximum B p n (ceiling n) := by
    have w := exact_peak h p n
    rwa [peak,ite_eq_right poor] at w
  exact ⟨e 3,e 4,e 5,e 6⟩

end Catena.Marks
