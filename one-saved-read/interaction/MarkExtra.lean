import MarkConservation

/-! Add one candidate slot at level p alone. Below p it has
the same report as the blank branch. No other level changes size. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {p i j k : Level P}

def accepts (p q : Level P) : Option Ink → Bool
  | some c => decide (P.sees p q ∨ c = blank)
  | none => decide (p = q)

abbrev four : Catalogue :=
  ⟨Option Ink,[none,some blank,some red,some blue],by
    intro x
    cases x with
    | none => exact .head _
    | some c => cases c <;> simp, inferInstance⟩

abbrev plus (p q : Level P) := filter four (accepts p q)

def old (p q : Level P) (c : Ink) : (plus p q).val :=
  ⟨some (branch p q c).val,(branch p q c).property⟩

def added (p : Level P) : (plus p p).val := ⟨none,decide_eq_true rfl⟩

theorem cases_plus (z : (plus p i).val) :
    (∃ c, z = old p i c) ∨ ∃ h : p = i, z = h ▸ added p := by
  obtain ⟨_|c,t⟩ := z
  · have eq : p = i := of_decide_eq_true t
    subst i; exact .inr ⟨rfl,rfl⟩
  · let x : (labelsAt p i).val := ⟨c,t⟩
    exact .inl ⟨c,Subtype.ext ((congrArg (fun y : (labelsAt p i).val => some y.val) (branch_label p i x)).symm)⟩

def restrictPlus (_h : P.sees i j) (z : (plus p j).val) : (plus p i).val :=
  match z.val with
  | some c => old p i c
  | none => if e : p = i then e ▸ added p else old p i blank

theorem old_cut (h : P.sees i j) (c : Ink) :
    restrictPlus (p:=p) h (old p j c) = old p i c :=
  Subtype.ext (congrArg (fun z : (labelsAt p i).val => some z.val) (branch_cut p h c))

theorem extra_cut (h : P.sees i p) (e : p ≠ i) :
    restrictPlus h (added p) = old p i blank := by
  simp [restrictPlus,added,e]

def enlarged (p : Level P) : Diagram P where
  cells := plus p
  cut := fun h x => restrictPlus h x
  stay i z := by
    rcases cases_plus z with ⟨c,rfl⟩ | ⟨rfl,rfl⟩
    · exact old_cut _ _
    · simp [restrictPlus,added] <;> rfl
  iter := by
    intro i j k h t x
    rcases cases_plus x with ⟨c,rfl⟩ | ⟨rfl,rfl⟩
    · rw [old_cut,old_cut,old_cut]
    · by_cases v : p = j
      · subst j
        have e : restrictPlus (P.self p) (added p) = added p := by simp [restrictPlus,added] <;> rfl
        exact congrArg (restrictPlus h) e
      · have e : p ≠ i := fun u => v (P.antisymm (u.symm ▸ h) t)
        rw [extra_cut t v,old_cut,extra_cut _ e]

end Catena.Marks
