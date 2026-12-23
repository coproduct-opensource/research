import ScopeExtract

/-! Three boundaries of byte equivalence. An empty interface has no
    contexts. A single execution with all rights can miss a latent
    permission. Correct code cannot authenticate its own input. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

attribute [local instance] Audit.allowedDec

def emptyTerms : Audit.Terms 0 :=
  ⟨Audit.regular 0,fun _ => Audit.invoice 0,fun _ _ => false,fun _ _ _ => false⟩

theorem empty_ok (ls : List Offer) : Admitted emptyTerms ⟨Audit.indexed 0,ls⟩ :=
  (admitted _ _).mp ⟨Audit.index_form _,fun w => Fin.elim0 w.1,fun w => Fin.elim0 w.1⟩

theorem empty (a : Audit.Batch 0) :
    let s : Term 0 := ⟨Audit.indexed 0,[]⟩
    let t : Term 0 := s.limit none
    Admitted emptyTerms s ∧ Admitted emptyTerms t ∧ Equal a emptyTerms s t ∧
      emit (normalize s) ≠ emit (normalize t) :=
  ⟨empty_ok _,empty_ok _,fun w => Fin.elim0 w.1,by decide⟩

def sharedOnly : Offer := ⟨true,false⟩
def copiedOnly : Offer := ⟨false,true⟩

theorem latent (a : Audit.Batch 2) :
    let s : Term 2 := ⟨Audit.aFirst,[]⟩
    let t := s.limit sharedOnly
    Admitted Audit.early s ∧ Admitted Audit.early t ∧
    (∀ w, source a Audit.early s w all = source a Audit.early t w all) ∧
    source a Audit.early s (0,true) copiedOnly ≠ source a Audit.early t (0,true) copiedOnly := by
  have h : Admitted Audit.early ⟨Audit.aFirst,[]⟩ := (admitted _ _).mp (by decide)
  refine ⟨h,h,fun _ => rfl,?_⟩
  intro e
  have k := congrArg Trace.route e
  rw [erased a h,erased a (t:=Term.limit ⟨Audit.aFirst,[]⟩ sharedOnly) h] at k
  contradiction

def fast : Term 2 := ⟨Audit.indexed 2,[]⟩

theorem fast_ok : Admitted Audit.free fast := (admitted _ _).mp (by decide)

theorem bad_issuance (a : Audit.Batch 2) :
    let w : Audit.Input 2 := (0,false)
    let bs := emit (normalize fast)
    check Audit.free fast bs = true ∧
    (interpret Audit.free.price 1 (Audit.cell a w) all bs).map Trace.answer = some true ∧
    (checkedRun a Audit.free fast w all bs).map Trace.answer = some false := by
  dsimp only
  have k := (checks Audit.free fast _).mpr ⟨by unfold Fits; decide,rfl,fast_ok⟩
  rw [checkedRun,ite_eq_left k,show Audit.cell a ((0,false) : Audit.Input 2) =
    Audit.bit (0,false) from funext (Audit.bit_law a _)]
  exact ⟨k,rfl,rfl⟩

theorem wire_limit : unpack 257 (pack [(256 : Fin 257)]) = some [0] ∧
    ∀ c (t : Term 257) bs, check c t bs = false := by
  refine ⟨rfl,fun c t bs => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => (by unfold Fits; decide : ¬ Fits 257) ((checks _ _ _).mp h).1

end Catena.Custody
