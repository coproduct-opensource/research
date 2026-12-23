import LocalTables

/-! An implementation can use arbitrary names for equivalent
    formats. The client contract constrains only observations. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

universe u v w z
variable {C : Frame.{u,v}} {D : Frame.{w,z}}

structure Display (C : Frame.{u,v}) (K : Kit) where
  form : C.Obj → Local K
  observe : ∀ {X Y : C.Obj}, (X ⟶ Y) → Move (form X).val (form Y).val
  unitProgram : ∀ X, observe (C.ident X) = model.ident _
  link : ∀ {X Y Z : C.Obj} (f : X ⟶ Y) (g : Y ⟶ Z),
    observe (f ≫ g) = model.comp (observe f) (observe g)

def Display.Detects (M : Display C K) :=
  ∀ {X Y : C.Obj} (p q : X ⟶ Y),
    (∀ a, (M.observe p).owner a = (M.observe q).owner a) →
    (∀ b, (M.observe p).guest b = (M.observe q).guest b) → p = q

def Display.Covers (M : Display C K) :=
  ∀ A : Local K, ∃ X, Nonempty (Iso (C:=model) (M.form X).val A.val)

def Display.Programs (M : Display C K) :=
  ∀ {X Y : C.Obj} (rows : Rows (M.form X).val (M.form Y).val)
    (f : (M.form X).val.owner.val → (M.form Y).val.owner.val)
    (g : (M.form X).val.guest.val → (M.form Y).val.guest.val),
    Emits rows f g → ∃ p : X ⟶ Y, (M.observe p).owner = f ∧ (M.observe p).guest = g

structure Presenter (C : Frame.{u,v}) (K : Kit) extends Display C K where
  same : toDisplay.Detects
  available : toDisplay.Covers
  install : toDisplay.Programs

def present (P : Presenter C K) : Comparison.Interpretation C (frame K) where
  obj := P.form
  map := P.observe
  identity := P.unitProgram
  composition := P.link
  faithful := by
    intro X Y p q e
    exact P.same p q (fun a => congrArg (fun k : Move (P.form X).val (P.form Y).val =>
      k.owner a) e) (fun b => congrArg (fun k : Move (P.form X).val (P.form Y).val =>
      k.guest b) e)
  full := by
    intro X Y f
    obtain ⟨p,l,r⟩ := P.install (X:=X) (Y:=Y) _ _ _ (reads f)
    exact ⟨p,Views.ext (congrFun l) (congrFun r)⟩
  represents := by
    intro A
    obtain ⟨X,⟨i⟩⟩ := P.available A
    exact ⟨X,⟨i.to,i.back,i.retrace,i.returnTrip⟩⟩

def literal (K : Kit) : Presenter (frame K) K where
  form X := X
  observe f := f
  same := fun _ _ => Views.ext
  unitProgram _ := rfl
  link _ _ := rfl
  available := fun X => ⟨X,⟨Comparison.identity _⟩⟩
  install := by
    intro X Y rows f g e
    have law := (table_language (X:=X.val) (Y:=Y.val) f g).mp ⟨rows,e⟩
    exact ⟨⟨f,g,law⟩,rfl,rfl⟩

variable (P : Presenter C K)

include P in
theorem requirements (v : K.has (visible bit)) :
    (PortableJoins C ∧ Offline C ↔ Elementary C) ∧
    (Elementary C ↔ Reconcile K ∧ (Flat K ∨ Private K)) :=
  ⟨fundamental,(Comparison.invariant (present P)).trans (two_view v)⟩

include P in
theorem force (v : K.has (visible bit)) (a : K.has A)
    (y : A.guest.val) (gap : ∀ x, A.report x ≠ y) :
    (PortableJoins C ∧ Offline C ↔ Reconcile K ∧ Private K) ∧
    (Elementary C ↔ Complete K) :=
  exact_gap (present P) v a y gap

end Catena.Universal.Views.Formats
