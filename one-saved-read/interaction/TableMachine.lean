import TableOperations

/-! Adapters with actual callable primitives can execute a validated
    row list directly. They need one initial routine and one local
    editor. Failure of a single edit is observable. No global choice
    turns a proof of existence into an adapter. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


structure Machine (M : Display C K) where
  start : ∀ X Y : C.Obj, Ready (M.form X).val (M.form Y).val → (X ⟶ Y)
  edit : ∀ {X Y : C.Obj}, (X ⟶ Y) → Edit (M.form X).val (M.form Y).val → Option (X ⟶ Y)
  law : ∀ {X Y : C.Obj} (p : X ⟶ Y) e,
    (edit p e).map M.observe = step (M.observe p) e

variable {M : Display C K} (D : Machine M)
variable {X Y : C.Obj}

def send (p : X ⟶ Y) : List (Edit (M.form X).val (M.form Y).val) → Option (X ⟶ Y)
  | [] => some p
  | e :: es => (D.edit p e).bind fun q => send q es

theorem execution (p : X ⟶ Y) (es : List (Edit (M.form X).val (M.form Y).val)) :
    (send D p es).map M.observe = run (M.observe p) es := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [send,run,← D.law]
    cases D.edit p e with
    | none => rfl
    | some q => exact ih q

def install (X Y : C.Obj) (f : Move (M.form X).val (M.form Y).val) :=
  send D (D.start X Y (ready f)) (compile f)

theorem installed (X Y : C.Obj) (f : Move (M.form X).val (M.form Y).val) :
    (install D X Y f).map M.observe = some f := by rw [install,execution,overwrite]

def load (X Y : C.Obj) (rs : Rows (M.form X).val (M.form Y).val) :=
  (decode rs).bind (install D X Y)

theorem checked (X Y : C.Obj) (rs : Rows (M.form X).val (M.form Y).val) :
    (load D X Y rs).map M.observe = decode rs := by
  rw [load]
  cases decode rs with
  | none => rfl
  | some f => exact installed D X Y f

theorem supplies (D : Machine M) : LocalEdits M := by
  apply (local_iff _).mpr
  intro X Y f
  obtain ⟨p,_,e⟩ := Option.map_eq_some_iff.mp (installed D X Y f)
  exact ⟨p,e⟩

def reference (K : Kit) : Machine (literal K).toDisplay where
  start _ _ := reset
  edit p e := step p e
  law p e := by change (step p e).map id = _; rw [Option.map_id]; rfl

end Catena.Instructions
