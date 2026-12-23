import TableUniform
import TableFilter

/-! Compile between any fixed pair of interface names. The same
    instructions apply in the service's own alphabets even when
    neither name is the mathematical format itself. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


variable {M : Display C K} {X Y : C.Obj}

def translate (M : Display C K) {X Y : C.Obj}
    (i : Iso (C:=model) (M.form X).val A) (j : Iso (C:=model) (M.form Y).val B)
    (f : Move A B) : Move (M.form X).val (M.form Y).val :=
  model.comp i.to (model.comp f j.back)

def restore (M : Display C K) {X Y : C.Obj}
    (i : Iso (C:=model) (M.form X).val A) (j : Iso (C:=model) (M.form Y).val B)
    (f : Move (M.form X).val (M.form Y).val) : Move A B :=
  model.comp (model.comp i.back f) j.to

variable (i : Iso (C:=model) (M.form X).val A) (j : Iso (C:=model) (M.form Y).val B)

theorem restored (f : Move A B) : restore M i j (translate M i j f) = f := by
  unfold restore translate
  erw [← model.assoc i.back,i.returnTrip,model.left,model.assoc,j.returnTrip,model.right]

def realize (D : Machine M) (i : Iso (C:=model) (M.form X).val A)
    (j : Iso (C:=model) (M.form Y).val B) (f : Move A B) : Option (Move A B) :=
  let rows := writeRows (translate M i j f)
  ((load D X Y rows).map M.observe).map (restore M i j)

theorem realized (D : Machine M) (f : Move A B) : realize D i j f = some f := by
  have e : decode (writeRows (translate M i j f)) = some (translate M i j f) :=
    (readback _ _).mpr (reads _)
  simp only [realize,checked,e,Option.map_some,restored]

/-- If a fixed interface has no such arrow, no algorithm returning
    a local program on these names can implement the requested map. -/
theorem implemented_iff (f : Move A B) :
    ∀ p : X ⟶ Y,
    restore M i j (M.observe p) = f ↔ M.observe p = translate M i j f := by
  intro p
  constructor
  · intro h
    rw [← h]
    unfold translate restore
    erw [model.assoc (model.comp i.back (M.observe p)),j.retrace,model.right,
      ← model.assoc i.to,i.retrace,model.left]
  · intro h
    rw [h,restored]

end Catena.Instructions
