import MarkCapacity

/-! The test designer may specify any finite list of recodings.
Total-count safety on responsive transfers turns every possible
tested output, even one in a failing ledger, into a unique input read. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B X Y : Diagram P} {R : Tests B}

def Sufficient (R : Tests B) :=
  Calibrated B ∧ ∀ {X Y : Diagram P} (F : Transfer B X Y), Pass R F → Responsive F →
    ∀ p, units Y p ≤ units X p

def Complete (R : Tests B) := ∀ {X Y : Diagram P} (F : Transfer B X Y), Pass R F →
  ∃ f : Map Y X, F = wires f ∧ ∀ g : Map Y X, F = wires g → f = g

def Exact (R : Tests B) :=
  Calibrated B ∧ ∀ (X : Diagram P) p, units (envelope R X) p ≤ units X p

theorem check_max (R : Tests B) : Sufficient R ↔ Exact R := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,fun X p => h _ (tested _ _) (retained c _ _) p⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun _ t ok p => Nat.le_trans (capacity t (ok p).1) (h _ _)⟩

def findPreimage {A D : Catalogue} (f : A.val → D.val) (onto : Function.Surjective f)
    (y : D.val) : {x // f x = y} :=
  let test := fun x => decide (f x = y)
  match e : A.values.find? test with
  | some x => ⟨x, by
    have t : test x = true := List.find?_some e
    exact of_decide_eq_true t⟩
  | none => False.elim (by
    obtain ⟨x,t⟩ := onto y
    exact List.find?_eq_none.mp e x (A.member x) (decide_eq_true t))

def position (h : Exact R) (X : Diagram P) (p : Level P) (t : Row (envelope R X) p) :
    { x // (includeRow R X).read p x = t } :=
  findPreimage (A:=X.cells p) (D:=(envelope R X).cells p) _
    (tight _ (embeddable R h.1 X p) (h.2 X p)) t

def decodeRow (h : Exact R) (X : Diagram P) : Map (envelope R X) X where
  read p v := (position h X p v).val
  agree := by
    intro i j e v
    apply embeddable R h.1 X i
    rw [← (includeRow R X).agree,(position h X j v).property,(position h X i _).property]

theorem complete (h : Exact R) : Complete R := by
  intro X Y F t
  let f := through (factor t) (decodeRow h X)
  have key (i : Level P) (y : Row Y i) :
      (includeRow R X).read i (f.read i y) = (factor t).read i y :=
    (position _ _ _ _).property
  refine ⟨f,funext (fun d => same (fun i y =>
    congrArg ((sample R X d).read i) (key i y).symm)),?_⟩
  intro g e
  apply same
  intro i y
  apply embeddable R h.1 X i
  rw [key]
  exact Subtype.ext (funext fun d => congrArg (fun u : Transfer B X Y =>
    (u d).read i y) e)

theorem test_character (R : Tests B) : Sufficient R ↔ Complete R := by
  refine ⟨fun h => complete ((check_max R).mp h),?_⟩
  intro h
  have all : Codense B := fun _ k => h _ (fun r _ => k r)
  let a := furnish (requires all)
  refine ⟨calibrated a,?_⟩
  intro X Y F t ok p
  obtain ⟨f,rfl,_⟩ := h _ t
  exact Nat.le_of_eq (conservation a (stable _) ok p).2

theorem sharp_tests (B : Diagram P) : (∃ R : Tests B, Sufficient R) ↔ Rich B := by
  constructor
  · rintro ⟨R,h⟩
    exact requires (fun _ k => (test_character R).mp h _ (fun r _ => k r))
  · intro h
    exact ⟨allTests B,(test_character _).mpr
      (fun _ k => (criterion B).mpr h _ ((all_iff _).mp k))⟩

end Catena.Marks
