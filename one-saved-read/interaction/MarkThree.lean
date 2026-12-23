import TwoViews

/-! A finite version of Lawvere's three-colour test. At one level
use only three binary questions. The input may be empty. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

inductive Ink where
  | blank
  | red
  | blue
  deriving DecidableEq, Repr

open Ink

def flash (i t : Ink) := if t = i then red else blank

def ternary : Catalogue :=
  ⟨Ink,[blank,red,blue],by intro t; cases t <;> simp, inferInstance⟩

variable {X : Type} {f : (X → Ink) → Ink}

def Respects (g : (X → Ink) → Ink) :=
  ∀ (t : Ink) (s : X → Ink), g (fun x => flash t (s x)) = flash t (g s)

theorem solid (h : Respects f) :
    f (fun _ => blank) = blank ∧ f (fun _ => red) = red := by
  have r := h red (fun _ => blank)
  have b := h blue (fun _ => blank)
  change f (fun _ => blank) = _ at r b
  have a : f (fun _ => blank) = blank := by
    cases e : f (fun _ => blank) <;> simp [e,flash] at r b ⊢
  exact ⟨a,by simpa [a,flash] using h blank (fun _ => blank)⟩

variable [DecidableEq X]

def dot (x z : X) := if z = x then red else blank
def showList (xs : List X) (z : X) := if z ∈ xs then red else blank

theorem pick (h : Respects f) (xs : List X)
    (v : f (showList xs) = red) : ∃ x, f (dot x) = red := by
  induction xs with
  | nil =>
    have p : showList ([] : List X) = fun _ => blank := by funext z; simp [showList]
    rw [p,(solid h).1] at v
    contradiction
  | cons a xs ih =>
    by_cases dup : a ∈ xs
    · apply ih
      have e : showList (a::xs) = showList xs := by
        funext x
        by_cases t : x = a
        · subst x; simp [showList,dup]
        · simp [showList,t]
      exact e ▸ v
    let u := fun z : X => if z = a then red else if z ∈ xs then blue else blank
    have r : (fun z => flash red (u z)) = dot a := by
      funext z; by_cases t : z = a <;> by_cases k : z ∈ xs <;> simp [u,dot,t,k,flash]
    have b : (fun z => flash blue (u z)) = showList xs := by
      funext z
      by_cases e : z = a
      · subst z; simp [u,flash,showList,dup]
      · by_cases k : z ∈ xs <;> simp [u,flash,showList,e,k]
    have c : (fun z => flash blank (u z)) =
        (fun z => flash blank (showList (a::xs) z)) := by
      funext z
      by_cases e : z = a <;> by_cases k : z ∈ xs <;> simp [showList,u,e,k,flash]
    cases m : f u with
    | red => exact ⟨a,by rw [← r,h,m]; rfl⟩
    | blue => exact ih (by rw [← b,h,m]; rfl)
    | blank =>
      have g := h blank u
      rw [c,h,v,m] at g
      contradiction

theorem projects (h : Respects f) (x : X) (hit : f (dot x) = red) (w : X → Ink) :
    f w = w x := by
  let u := fun z : X => if z = x then red else if w z = w x then blue else blank
  have r : (fun z => flash red (u z)) = dot x := by
    funext z
    by_cases e : z = x <;> by_cases k : w z = w x <;> simp [u,dot,e,k,flash]
  have a := h red u
  rw [r,hit] at a
  have yes : f u = red := by
    cases e : f u <;> simp [e,flash] at a ⊢
  have b : (fun z => flash blank (u z)) =
      (fun z => flash blank (flash (w x) (w z))) := by
    funext z
    by_cases e : z = x
    · subst z; simp [u,flash]
    · by_cases k : w z = w x <;> simp [u,flash,e,k]
  have q := h blank u
  rw [b,h,h,yes] at q
  by_cases e : f w = w x
  · exact e
  · simp [e,flash] at q

/-- Read the responsible input with one binary mark per candidate. -/
def point {A : Catalogue} (g : (A.val → Ink) → Ink) (h : Respects g) :
    { x : A.val // ∀ w, g w = w x } :=
  let tested := fun x => decide (g (dot x) = red)
  match e : A.values.find? tested with
  | some x => ⟨x,projects h x (by have v : tested x = true := List.find?_some e; exact of_decide_eq_true v)⟩
  | none => False.elim (by
    have all : showList A.values = fun _ => red := by funext i; simp [showList,A.member]
    obtain ⟨i,v⟩ := pick h A.values (by rw [all]; exact (solid h).2)
    exact List.find?_eq_none.mp e i (A.member _) (decide_eq_true v))

end Catena.Marks
