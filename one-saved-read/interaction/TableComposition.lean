import TableMachine
import TableUniform

/-! The compiler respects identity and sequential composition at
    observable equality. Every compatible local target is determined
    by what it does at the two readouts. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


variable {M : Display C K} (D : Machine M) (h : M.Detects)

def output (X Y : C.Obj) (f : Move (M.form X).val (M.form Y).val) :=
  (compileOn D X Y f).val

theorem meaning (X Y : C.Obj) (f : Move (M.form X).val (M.form Y).val) :
    M.observe (output D X Y f) = f := (compileOn D X Y f).property

include h in
theorem identity (X : C.Obj) :
    output D X X (model.ident _) = C.ident X :=
  ((unique D h X X _ _).mp (M.unitProgram X)).symm

include h in
theorem sequence (X Y Z : C.Obj) (f : Move (M.form X).val (M.form Y).val)
    (g : Move (M.form Y).val (M.form Z).val) :
    output D X Z (model.comp f g) = C.comp (output D X Y f) (output D Y Z g) := by
  symm
  apply (unique D h _ _ _ _).mp
  rw [M.link,meaning,meaning]

include h in
theorem recover {X Y : C.Obj} (p : X ⟶ Y) :
    output D X Y (M.observe p) = p :=
  ((unique D h X Y _ p).mp rfl).symm

theorem faithful (X Y : C.Obj) (f g : Move (M.form X).val (M.form Y).val) :
    output D X Y f = output D X Y g ↔ f = g :=
  ⟨fun e => (meaning _ _ _ _).symm.trans ((congrArg M.observe e).trans (meaning _ _ _ _)),
   congrArg (output D X Y)⟩

end Catena.Instructions
