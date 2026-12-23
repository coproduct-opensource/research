import MarkSpoof

/-! Even an ordinary unweighted total increases from three to four. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {X B : Diagram P} {p : Level P}

def units (X : Diagram P) (p : Level P) := (rows (X.cells p)).length

theorem unit_price (d : Map X B) (p : Level P) :
    amount d (p:=p) (fun _ => 1) = units X p := by
  change value (fun _ => 1) (rows (X.cells p)) = _
  unfold units
  have each {A : Type} (xs : List A) : value (fun _ => 1) xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change 1 + value _ xs = xs.length+1
      rw [ih,Nat.add_comm]
  exact each _

theorem listing (A : Catalogue) (xs : List A.val) (cover : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    (rows A).length = xs.length :=
  Nat.le_antisymm (length_bound (cleaned A.values) fun {_} _ => cover _)
    (length_bound nd fun {_} _ => listed _ _)

theorem three_units (p : Level P) : units (branches p) p = 3 := by
  let l : List (labelsAt p p).val := [branch p p blank,branch p p red,branch p p blue]
  have cover (x : (labelsAt p p).val) : x ∈ l := by
    have h := branch_label p p x
    suffices ∀ c, branch p p c ∈ l from h ▸ this x.val
    intro c
    cases c <;> simp [l]
  have neq (a b : Ink) (ne : a ≠ b) : branch p p a ≠ branch p p b :=
    fun h => ne (named p h)
  have nd : l.Nodup := by
    simp [l,neq blank red (by decide),neq blank blue (by decide),neq red blue (by decide)]
  exact listing ((branches p).cells p) l cover nd

theorem new_ne (p : Level P) (c : Ink) : added p ≠ old p p c := by
  intro h
  cases h

theorem old_ne (p : Level P) (a b : Ink) (ne : a ≠ b) : old p p a ≠ old p p b := by
  intro eq
  have h := congrArg (fun z : (plus p p).val => z.val) eq
  exact ne (named p (Subtype.ext (Option.some.inj h)))

theorem four_units (p : Level P) : units (enlarged p) p = 4 := by
  let l : List (plus p p).val := [added p,old p p blank,old p p red,old p p blue]
  have cover (x : (plus p p).val) : x ∈ l := by
    rcases cases_plus x with ⟨c,rfl⟩ | ⟨_,rfl⟩
    · cases c <;> simp [l]
    · exact .head _
  have nd : l.Nodup := by
    simp [l,new_ne,old_ne p blank red (by decide),old_ne p blank blue (by decide),
      old_ne p red blue (by decide)]
  exact listing ((enlarged p).cells p) l cover nd

end Catena.Marks
