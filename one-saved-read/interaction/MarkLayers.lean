import MarkHistory

/-! The two levels of a service. False denotes a public report
and true a private row. The only proper restriction is reporting. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal.Views

abbrev layers : Levels where
  points := bit
  sees a b := (a : Bool) = true → (b : Bool) = true
  test := fun (a b : Bool) => inferInstanceAs (Decidable (a = true → b = true))
  self := fun _ => id
  chain := fun h k => k ∘ h
  antisymm := by
    intro a b h k
    cases a <;> cases b <;> first | rfl | exact (Bool.noConfusion (h rfl)) | exact (Bool.noConfusion (k rfl))

abbrev table (A : Site) : Bool → Catalogue
  | false => A.guest
  | true => A.owner

def readAt (A : Site) : ∀ (i j : Bool), layers.sees i j → (table A j).val → (table A i).val
  | false,false,_ => id
  | false,true,_ => A.report
  | true,true,_ => id
  | true,false,h => False.elim (Bool.noConfusion (h rfl))

abbrev layered (A : Site) : Diagram layers where
  cells := table A
  cut := fun {i j} => readAt A i j
  stay := by intro i x; cases i <;> rfl
  iter := by
    intro i j k h t x
    cases i <;> cases j <;> cases k <;> first
      | rfl
      | exact False.elim (Bool.noConfusion (h rfl))
      | exact False.elim (Bool.noConfusion (t rfl))

variable {A B D : Site}

def either (f : Move A B) : ∀ b : Bool, Row (layered A) b → Row (layered B) b
  | false => f.guest
  | true => f.owner

def lift (f : Move A B) : Map (layered A) (layered B) where
  read := either f
  agree := by
    intro i j h x
    cases i <;> cases j <;> first
      | rfl
      | exact f.preserves x
      | exact False.elim (Bool.noConfusion (h rfl))

def lowerMap (f : Map (layered A) (layered B)) : Move A B :=
  ⟨f.read true,f.read false,fun x => f.agree (p:=false) (q:=true) (fun _ => rfl) x⟩

theorem lifts (f : Map (layered A) (layered B)) : lift (lowerMap f) = f := by
  apply same
  intro p x
  cases p <;> rfl

theorem lowers (f : Move A B) : lowerMap (lift f) = f := rfl

theorem uses (f : Move A B) (g : Move B D) :
    lift (model.comp f g) = through (lift f) (lift g) := by
  apply same
  intro p x
  cases p <;> rfl

def unlayer (X : Diagram layers) : Site :=
  ⟨X.cells true,X.cells false,X.cut (p:=false) (q:=true) (fun _ => rfl)⟩

end Catena.Marks
