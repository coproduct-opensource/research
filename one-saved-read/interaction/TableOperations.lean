import TableInput

/-! Client tests. A start supplies one unspecified routine whenever
    the input and output supports permit any. Each other operation
    edits a single location of an already installed routine. Nothing
    asks the service to accept a complete table. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


variable (M : Display C K)

inductive Key where
  | start | group | vacant | detail
  deriving DecidableEq, Repr

def Can (X Y : C.Obj) (f : Move (M.form X).val (M.form Y).val) :=
  ∃ p : X ⟶ Y, M.observe p = f

def Allows : Key → Prop
  | .start => ∀ X Y : C.Obj, Ready (M.form X).val (M.form Y).val → Nonempty (X ⟶ Y)
  | .group => ∀ {X Y : C.Obj} (p : X ⟶ Y) x y, Can M X Y (group (M.observe p) x y)
  | .vacant => ∀ {X Y : C.Obj} (p : X ⟶ Y) u b h, Can M X Y (vacant (M.observe p) u b h)
  | .detail => ∀ {X Y : C.Obj} (p : X ⟶ Y) x y h, Can M X Y (detail (M.observe p) x y h)

def LocalEdits := ∀ key, Allows M key

def Total := ∀ X Y : C.Obj, ∀ f, Can M X Y f

theorem single (h : LocalEdits M) {X Y : C.Obj} (p : X ⟶ Y)
    (e : Edit (M.form X).val (M.form Y).val) {q}
    (ok : step (M.observe p) e = some q) : Can M X Y q := by
  cases e with
  | group x y => cases ok; exact h .group p x y
  | vacant u b =>
    rw [step] at ok
    split at ok
    · cases ok; exact h .vacant p u b (by assumption)
    · contradiction
  | detail x y =>
    rw [step] at ok
    split at ok
    · cases ok; exact h .detail p x y (by assumption)
    · contradiction

theorem execute (h : LocalEdits M) {X Y : C.Obj} (p : X ⟶ Y)
    (es : List (Edit (M.form X).val (M.form Y).val)) {q}
    (ok : run (M.observe p) es = some q) : Can M X Y q := by
  induction es generalizing p with
  | nil => exact ⟨p,Option.some.inj ok⟩
  | cons e es ih =>
    rw [run,Option.bind_eq_some_iff] at ok
    obtain ⟨b,s,f⟩ := ok
    obtain ⟨r,rfl⟩ := single M h p e s
    exact ih r f

theorem local_iff : LocalEdits M ↔ Total M := by
  constructor
  · intro h X Y f
    obtain ⟨p⟩ := h .start X Y (ready f)
    exact execute M h p (compile f) (overwrite _ _)
  · intro t k
    cases k with
    | start =>
      intro X Y h
      obtain ⟨p,_⟩ := t X Y (reset h)
      exact ⟨p⟩
    | group => exact fun {_ _} _ _ _ => t _ _ _
    | vacant | detail => exact fun {_ _} _ _ _ _ => t _ _ _

theorem basis : LocalEdits M ↔ M.Programs := by
  rw [local_iff]
  constructor
  · intro t X Y rows f g h
    obtain ⟨p,e⟩ := t X Y ⟨f,g,(table_language f g).mp ⟨rows,h⟩⟩
    exact ⟨p,congrArg Move.owner e,congrArg Move.guest e⟩
  · intro t X Y f
    obtain ⟨p,a,b⟩ := t (X:=X) (Y:=Y) _ _ _ (reads f)
    exact ⟨p,Views.ext (congrFun a) (congrFun b)⟩

def presenter (same : M.Detects) (names : M.Covers) (ops : LocalEdits M) : Presenter C K :=
  ⟨M,same,names,(basis M).mp ops⟩

end Catena.Instructions
