import TableTransport
import OneSaving

/-! A request only for a single ledger value, after routines that
    the service can run, with the matching inclusion returned as
    another installed routine at the same service. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


open Audit.Geometry

variable (M : Display C K)

def Selects (Y : C.Obj) (x : (M.form Y).val.owner.val) :=
  ∀ (X : C.Obj) (p : X ⟶ Y), ∃ (Z : C.Obj) (m : Z ⟶ X),
    Log (M.observe p) (Audit.Geometry.constant (M.form X).val x) (M.observe m)

theorem selection (names : M.Covers) (ops : LocalEdits M)
    (Y : C.Obj) (x : (M.form Y).val.owner.val) :
    Selects M Y x ↔ FilterAt K (M.form Y).val x := by
  have total := (local_iff _).mp ops
  constructor
  · intro s A a f
    obtain ⟨X,⟨i⟩⟩ := names ⟨A,a⟩
    obtain ⟨p,e⟩ := total X Y (model.comp i.to f)
    obtain ⟨Z,m,w⟩ := s X p
    rw [e] at w
    exact ⟨_,(M.form Z).property,_,original_log i f (Audit.Geometry.constant A x) w⟩
  · intro s X p
    obtain ⟨D,d,m,h⟩ := s _ (M.form X).property (M.observe p)
    obtain ⟨Z,⟨i⟩⟩ := names ⟨D,d⟩
    obtain ⟨z,e⟩ := total Z X (model.comp i.to m)
    refine ⟨Z,z,?_⟩
    rw [e]
    exact named_log i h

variable {n : Nat} {a : Audit.Batch n}

structure Saving (a : Audit.Batch n) where
  desk : Audit.Desk n
  lawful : Audit.Correct a desk
  less : Audit.Geometry.Saving desk
  file : C.Obj
  ledger : Ledger desk (M.form file).val
  slot : Fin n

def Match (v : Saving M a) := Selects M v.file (v.ledger.save (v.slot,true))

theorem pilot (names : M.Covers) (ops : LocalEdits M) (v : Saving M a)
    (m : Match M v) : Pilot K a :=
  ⟨v.desk,v.lawful,v.less,_,(M.form v.file).property,v.ledger,v.slot,
    (selection M names ops _ _).mp m⟩

theorem stored (names : M.Covers) (ops : LocalEdits M) (v : Saving M a) :
    Match M v ↔ Formats.Complete K := by
  constructor
  · exact fun s => ((one_saving K a).mp (pilot M names ops v s)).1
  · intro c
    apply (selection M names ops _ _).mpr
    exact fun _ u f => Audit.Geometry.recovered c u (M.form v.file).property f _

end Catena.Instructions
