import MarkSites

/-! One context can be marked independently. The three choices
are indistinguishable at every level unable to see that context. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {B X Y : Diagram P} {p : Level P}

def shade (a : Triple B p) (i : Ink) := (a.arms i).val p

def paint (a : Triple B p) (w : Row X p → Ink) : Map X B where
  read q x := if h : P.sees p q then (a.arms (w (X.cut h x))).val q
    else (a.arms blank).val q
  agree := by
    intro i j h x
    by_cases u : P.sees p i
    · simp only [dite_eq_left u,dite_eq_left (P.chain u h),X.iter, Section.restrict]
    · simp only [dite_eq_right u]
      split
      · rw [Section.restrict,a.shared i u _ blank]
      · exact Section.restrict _ h

theorem here (a : Triple B p) (w : Row X p → Ink) (x : Row X p) :
    (paint a w).read p x = shade a (w x) := by
  simp only [paint,dite_eq_left (P.self p),X.stay,shade]

theorem pulled (a : Triple B p) (g : Map Y X) (w : Row X p → Ink) :
    through g (paint a w) = paint a (fun x => w (g.read p x)) := by
  apply same
  intro q x
  by_cases u : P.sees p q <;> simp [through,paint,u,g.agree]

theorem nested (a : Triple B p) (w : Row X p → Ink) (f : Row B p → Ink) :
    through (paint a w) (paint a f) = paint a (fun x => f (shade a (w x))) := by
  rw [pulled]
  simp only [here]

def tint (b z : Row B p) := if z = b then red else blank

def decode (a : Triple B p) (b : Row B p) : Ink :=
  if b = shade a red then red else if b = shade a blue then blue else blank

theorem read_ink (a : Triple B p) (i : Ink) : decode a (shade a i) = i := by
  have refl (x y : Ink) : shade a x = shade a y ↔ x = y := ⟨fun h => a.separate h,congrArg (shade a)⟩
  cases i <;> simp [decode,refl]

abbrev Basis (B : Diagram P) := ∀ p : Level P, Triple B p

def Checks (a : Basis B) (F : Transfer B X Y) :=
  ∀ p (b : Row B p), Commutes F (paint (a p) (tint b))

end Catena.Marks
