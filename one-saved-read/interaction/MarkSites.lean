import MarkThree

/-! A finite partially ordered family of observations. Restriction
from q to p forgets distinctions. An object can have repeated entries
in a catalogue. Its elements, rather than their indices, are the slots. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

structure Levels where
  points : Catalogue
  sees : points.val → points.val → Prop
  test : DecidableRel sees
  self : ∀ p, sees p p
  chain : ∀ {p q r}, sees p q → sees q r → sees p r
  antisymm : ∀ {p q}, sees p q → sees q p → p = q

abbrev Level (P : Levels) := P.points.val

variable {P : Levels}

instance (p q : Level P) : Decidable (P.sees p q) := P.test _ _

structure Diagram (P : Levels) where
  cells : Level P → Catalogue
  cut : ∀ {p q : Level P}, P.sees p q → (cells q).val → (cells p).val
  stay : ∀ p x, cut (P.self p) x = x
  iter : ∀ {p q r} (h : P.sees p q) (k : P.sees q r) x,
    cut h (cut k x) = cut (P.chain h k) x

abbrev Row (X : Diagram P) (p : Level P) := (X.cells p).val

structure Map (X Y : Diagram P) where
  read : ∀ p, Row X p → Row Y p
  agree : ∀ {p q} (h : P.sees p q) x, Y.cut h (read q x) = read p (X.cut h x)

variable {A B X Y Z : Diagram P}

theorem same {f g : Map X Y} (h : ∀ p x, f.read p x = g.read p x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun p => funext (h p)

def skip (X : Diagram P) : Map X X := ⟨fun _ x => x,by intros; rfl⟩

def through (f : Map X Y) (g : Map Y Z) : Map X Z where
  read p x := g.read p (f.read p x)
  agree h x := by rw [g.agree, f.agree]

structure Section (B : Diagram P) where
  val : ∀ q, Row B q
  restrict : ∀ {i j} (h : P.sees i j), B.cut h (val j) = val i

structure Triple (B : Diagram P) (p : Level P) where
  arms : Ink → Section B
  separate : Function.Injective (fun c => (arms c).val p)
  shared : ∀ q, ¬ P.sees p q → ∀ a b, (arms a).val q = (arms b).val q

def Rich (B : Diagram P) := ∀ p, Nonempty (Triple B p)

abbrev Transfer (B X Y : Diagram P) := Map X B → Map Y B

def Commutes (F : Transfer B X Y) (r : Map B B) :=
  ∀ d, F (through d r) = through (F d) r

def Uniform (F : Transfer B X Y) := ∀ r, Commutes F r

def wires (f : Map Y X) : Transfer B X Y := fun d => through f d

theorem stable (f : Map Y X) : Uniform (B:=B) (wires f) := by
  intro r d; rfl

def Codense (B : Diagram P) := ∀ {X Y : Diagram P} (F : Transfer B X Y), Uniform F →
  ∃ f : Map Y X, F = wires f ∧ ∀ g : Map Y X, F = wires g → f = g

end Catena.Marks
