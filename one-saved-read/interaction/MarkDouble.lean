import MarkHistory

/-! A minimal calibration. At each level the first two of three
coherently visible branches must be distinguishable. This single test
per level supplies all binary experiments on every finite input. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {B X Y : Diagram P} {p : Level P}

structure Double (B : Diagram P) (p : Level P) where
  demo : Map (branches p) B
  distinct : marks demo blank ≠ marks demo red

theorem pairOf (h : Calibrated B) (p : Level P) : Nonempty (Double B p) := by
  obtain ⟨d,e⟩ := (h (branches p) p).1 (branch p p blank) (branch p p red)
    (fun w => absurd (named p w) (by decide))
  exact ⟨d,e⟩

def letter (b : Bool) : Ink := if b then red else blank

def signal (t : Double B p) (v : Bool) := marks t.demo (letter v)

theorem sees_signal (t : Double B p) : Function.Injective (signal t) := by
  intro u v h
  cases u <;> cases v <;> first
    | rfl
    | exact False.elim (t.distinct h)
    | exact False.elim (t.distinct h.symm)

def markBits (t : Double B p) (f : Row X p → Bool) : Map X B where
  read q x := if h : P.sees p q then (spectrum t.demo (letter (f (X.cut h x)))).val q
    else (spectrum t.demo blank).val q
  agree := by
    intro i j h x
    by_cases u : P.sees p i
    · simp only [dite_eq_left u,dite_eq_left (P.chain u h),X.iter,Section.restrict]
    · simp only [dite_eq_right u]
      split
      · rw [Section.restrict,invisible _ _ u _ blank]
      · exact Section.restrict _ h

theorem signal_here (t : Double B p) (f : Row X p → Bool) (x : Row X p) :
    (markBits t f).read p x = signal t (f x) := by
  simp only [markBits,dite_eq_left (P.self p),X.stay]; rfl

theorem observed (t : Double B p) (d : Map X B) (f : Row B p → Bool) :
    through d (markBits t f) = markBits t (fun x => f (d.read p x)) := by
  apply same
  intro q x
  by_cases u : P.sees p q <;> simp [through,markBits,u,d.agree]

theorem calibration (B : Diagram P) :
    Calibrated B ↔ ∀ p, Nonempty (Double B p) := by
  refine ⟨pairOf,?_⟩
  intro h X p
  obtain ⟨t⟩ := h p
  let m (x : Row X p) := markBits (X:=X) t (fun z => decide (z = x))
  let b := markBits (X:=X) t fun _ => false
  have yes (x) : (m x).read p x = signal t true := by simp [m,signal_here]
  have no (x z) (e : z ≠ x) : (m x).read p z = signal t false := by
    simp [m,signal_here,e]
  constructor
  · intro x z e
    exact ⟨m x,fun k => Bool.noConfusion (sees_signal t
      ((yes x).symm.trans (k.trans (no _ _ (Ne.symm e)))))⟩
  · intro x
    exact ⟨m x,b,x,fun z n => (no _ _ n).trans (signal_here (X:=X) t (fun _ => false) z).symm,
      fun k => Bool.noConfusion (sees_signal t ((yes x).symm.trans
        (k.trans (signal_here (X:=X) t (fun _ => false) x))))⟩

theorem challenge (B : Diagram P) :
    (∀ p, ¬ Uniform (fourth B p)) ↔ ∃ R : Tests B, Sufficient R := by
  rw [sharp_tests]
  constructor
  · intro h p
    by_cases k : Nonempty (Triple B p)
    · exact k
    · exact False.elim (h p (fun r => also_four (blind k r)))
  · intro h p v
    obtain ⟨c,s⟩ := (safety B).mpr ((criterion B).mpr h)
    have e := s _ v (convincing c p) p
    rw [four_units,three_units] at e
    exact absurd e (by decide)

end Catena.Marks
