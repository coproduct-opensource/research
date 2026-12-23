import MarkPalette

/-! Read a candidate transfer through allowed input positions only.
Test each input for possible influence and each output pair for
distinguishability. Neither test compares totals. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {B X Y : Diagram P} {p : Level P}

def Distinguishes (F : Transfer B X Y) (p : Level P) :=
  ∀ y z : Row Y p, y ≠ z → ∃ d, (F d).read p y ≠ (F d).read p z

def Matters (F : Transfer B X Y) (p : Level P) :=
  ∀ x : Row X p, ∃ d e y, (∀ w, w ≠ x → d.read p w = e.read p w) ∧
    (F d).read p y ≠ (F e).read p y

abbrev Rule (X Y : Diagram P) := ∀ p, Row Y p → Row X p → Prop

def Local (F : Transfer B X Y) (grant : Rule X Y) :=
  ∀ p y d e, (∀ x, grant p y x → d.read p x = e.read p x) → (F d).read p y = (F e).read p y

def Approved (f : Map Y X) (grant : Rule X Y) := ∀ p y, grant p y (f.read p y)

def singled (a : Triple B p) (x : Row X p) := paint (X:=X) a (dot x)
def clear (a : Triple B p) (X : Diagram P) := paint (X:=X) a (fun _ => blank)

theorem other (a : Triple B p) {x z : Row X p} (ne : z ≠ x) :
    (singled a x).read p z = (clear a X).read p z := by
  simp [singled,clear,here,dot,ne]

theorem active (a : Triple B p) (x : Row X p) :
    (singled a x).read p x ≠ (clear a X).read p x := by
  simp only [singled,clear,here,dot,ite_true]
  intro e
  exact absurd (a.separate e) (by decide)

theorem distinct (a : Triple B p) {x z : Row X p} (ne : x ≠ z) :
    (singled a x).read p x ≠ (singled a x).read p z := by
  intro e
  simp only [singled,here,dot,ite_true,ite_eq_right (Ne.symm ne)] at e
  exact absurd (a.separate e) (by decide)

variable (f : Map Y X)

theorem no_copy (a : Triple B p) :
    Distinguishes (B:=B) (wires f) p ↔ Function.Injective (f.read p) := by
  constructor
  · intro h y z e
    by_cases same : y = z
    · exact same
    obtain ⟨d,v⟩ := h y z same
    exact False.elim (v (congrArg (d.read p) e))
  · intro inj y z ne
    exact ⟨singled a (f.read p y),distinct a (fun e => ne (inj e))⟩

theorem no_loss (a : Triple B p) :
    Matters (B:=B) (wires f) p ↔ Function.Surjective (f.read p) := by
  constructor
  · intro h x
    obtain ⟨d,e,y,only,ne⟩ := h x
    exact ⟨y,by
      by_cases b : f.read p y = x
      · exact b
      · exact False.elim (ne (only _ b))⟩
  · intro hits x
    obtain ⟨y,rfl⟩ := hits x
    exact ⟨singled a (f.read p y),clear a X,y,fun _ h => other _ h,active a _⟩

theorem only_grants (a : Basis B) (g : Rule X Y) [∀ q y x, Decidable (g q y x)] :
    Local (B:=B) (wires f) g ↔ Approved f g := by
  constructor
  · intro h q y
    let x := f.read q y
    by_cases k : g q y x
    · exact k
    apply False.elim
    apply active (a q) x
    exact h q y (singled (a q) x) (clear (a q) X) (fun z given =>
      other (a q) (x:=x) (fun e => k (e ▸ given)))
  · exact fun h q y d e available => available _ (h q y)

end Catena.Marks
