import Presenter

/-! Deletion controls for the assumptions on pure programs and
    coverage. A mandatory default preserves all formats and pairs. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

structure Defaulted where
  val : Site
  base : val.owner.val → val.owner.val
  unique : ∀ i j, base i = base j

structure Preserving (a b : Defaulted) where
  run : Move a.val b.val
  keep : ∀ x, run.owner (a.base x) = b.base (run.owner x)

def fixed (X : Site) : Defaulted where
  val := X
  base a := X.owner.values.head (by
    intro e
    exact List.not_mem_nil (e ▸ X.owner.member a))
  unique _ _ := rfl

theorem same_flow {a b : Defaulted} (r s : Preserving a b) (e : r.run = s.run) :
    r = s := by
  cases r
  cases s
  congr

def defaults : Frame where
  Obj := Defaulted
  Term := Preserving
  ident _ := ⟨model.ident _,fun _ => rfl⟩
  comp f g := ⟨model.comp f.run g.run,
    fun x => (congrArg g.run.owner (f.keep x)).trans (g.keep _)⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  empty := fixed unit
  forget _ := ⟨model.forget _,fun _ => rfl⟩
  trivial _ := same_flow _ _ (Views.ext (fun _ => rfl) (fun _ => rfl))
  joint a b := ⟨pair a.val b.val,fun x => (a.base x.1,b.base x.2),
    fun _ _ => Prod.ext (a.unique _ _) (b.unique _ _)⟩
  first _ _ := ⟨model.first _ _,fun _ => rfl⟩
  second _ _ := ⟨model.second _ _,fun _ => rfl⟩
  pack f g := ⟨model.pack f.run g.run,fun x => Prod.ext (f.keep x) (g.keep x)⟩
  take₁ _ _ := rfl
  take₂ _ _ := rfl
  rebuild _ := rfl

def fixedRows : Display defaults all where
  form X := ⟨X.val,trivial⟩
  observe r := r.run
  unitProgram _ := rfl
  link _ _ := rfl

theorem fixed_covers : fixedRows.Covers :=
  fun X => ⟨fixed X.val,⟨Comparison.identity _⟩⟩

theorem fixed_detects : fixedRows.Detects :=
  fun p q a b => same_flow p q (Views.ext a b)

theorem fixed_obstruction : ¬ Elementary defaults := by
  intro h
  obtain ⟨t⟩ := h.truth
  let g := fixed guestOnly
  let m := defaults.forget g
  have mono : Monic (C:=defaults) m :=
    fun x y _ => same_flow _ _ (Views.ext (fun i => Fin.elim0 (x.run.owner i)) (fun _ => rfl))
  obtain ⟨f,w⟩ := t.name (observed m mono)
  have e : f.run.owner () = t.yes.run.owner () :=
    (f.keep ()).trans ((t.obj.unique _ _).trans (t.yes.keep ()).symm)
  have same : f = t.yes := same_flow _ _ (owners_determine (clear done).total (fun _ => e))
  obtain ⟨s,_⟩ := (w (defaults.ident _)).mp same
  exact Fin.elim0 (s.run.owner ())

theorem omit_tables :
    fixedRows.Covers ∧ fixedRows.Detects ∧ ¬fixedRows.Programs ∧
      Reconcile all ∧ Private all ∧ ¬Elementary defaults := by
  have r : Reconcile all := above.2.2.2.1
  have a := above.2.2.1
  refine ⟨fixed_covers,fixed_detects,?_,above.2.2.2.1,a,fixed_obstruction⟩
  intro i
  let p : Presenter defaults all := ⟨fixedRows,fixed_detects,fixed_covers,i⟩
  exact fixed_obstruction ((requirements p trivial).2.mpr ⟨r,Or.inr a⟩)

def fewer : Display (frame separated) all where
  form X := ⟨X.val,trivial⟩
  observe r := r
  unitProgram _ := rfl
  link _ _ := rfl

theorem omit_formats :
    fewer.Programs ∧ fewer.Detects ∧ ¬fewer.Covers ∧
      Reconcile all ∧ Private all ∧ ¬Elementary (frame separated) := by
  have p : fewer.Programs := (literal separated).install
  have d : fewer.Detects := (literal separated).same
  have n := without_private.2.2.2.2
  refine ⟨p,d,?_,above.2.2.2.1,above.2.2.1,n⟩
  intro f
  let q : Presenter (frame separated) all := ⟨fewer,d,f,p⟩
  exact n ((requirements q trivial).2.mpr ⟨above.2.2.2.1,Or.inr above.2.2.1⟩)

end Catena.Universal.Views.Formats
