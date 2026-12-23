import TableMachine

/-! Per-table existence is weaker as data than a callable loader.
    Realizers translate both ways without choosing a program from
    an existence proof. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


variable {M : Display C K}

def Uniform (M : Display C K) :=
  ∀ X Y : C.Obj, (f : Move (M.form X).val (M.form Y).val) → {p : X ⟶ Y // M.observe p = f}

def compileOn (D : Machine M) : Uniform M := by
  intro X Y f
  have ok := installed D X Y f
  cases e : install D X Y f with
  | none => rw [e] at ok; contradiction
  | some p => rw [e] at ok; exact ⟨p,Option.some.inj ok⟩

def emulate (w : Uniform M) : Machine M where
  start X Y h := (w X Y (reset h)).val
  edit {X Y} p e := (step (M.observe p) e).map fun f => (w X Y f).val
  law := by
    intro X Y p e
    cases step (M.observe p) e with
    | none => rfl
    | some f => exact congrArg some (w X Y f).property

theorem uniform (M : Display C K) :
    Nonempty (Machine M) ↔ Nonempty (Uniform M) :=
  ⟨fun ⟨d⟩ => ⟨compileOn d⟩,fun ⟨f⟩ => ⟨emulate f⟩⟩

theorem unique (d : Machine M) (h : M.Detects) (X Y : C.Obj)
    (f : Move (M.form X).val (M.form Y).val) (p : X ⟶ Y) :
    M.observe p = f ↔ p = (compileOn d X Y f).val := by
  have ok := (compileOn d X Y f).property
  constructor
  · intro e
    have b := e.trans ok.symm
    exact h _ _ (congrFun (congrArg Move.owner b)) (congrFun (congrArg Move.guest b))
  · intro e
    exact e.symm ▸ ok

end Catena.Instructions
