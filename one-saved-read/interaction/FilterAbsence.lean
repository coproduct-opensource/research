import FilterLimits

/-! Matching only the private rows is weaker. A service can discard all
    public records with no private preimage and still give the right
    answer for every private row and for the fast review itself. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {A B H : Site}

def reached : Kit where
  has := Whole
  blank _ := ⟨(),rfl⟩
  join := join_whole

def reachable (f g : Move A B) : Mask A where
  owner := (agreeing f g).owner
  guest := may A (agreeing f g).owner
  down x h := may_iff.mpr ⟨x,rfl,h⟩

theorem trimmed (f g : Move A B) :
    reached.has (accepted (reachable f g)) ∧
    (∀ x, (reachable f g).owner x = true ↔ f.owner x = g.owner x) ∧
    (∀ y, (reachable f g).guest y = true ↔
      ∃ x, A.report x = y ∧ f.owner x = g.owner x) ∧
    ∀ y, (reachable f g).guest y = true → f.guest y = g.guest y := by
  have all (y : A.guest.val) : (reachable f g).guest y = true ↔
      ∃ x, A.report x = y ∧ f.owner x = g.owner x := by
    unfold reachable
    change may A _ y = true ↔ _
    rw [may_iff]
    simp [agreeing]
  refine ⟨?_,fun _ => decide_eq_true_iff,all,?_⟩
  · intro z
    obtain ⟨x,e,k⟩ := (all _).mp z.property
    exact ⟨⟨x,decide_eq_true k⟩,Subtype.ext e⟩
  · intro y h
    obtain ⟨x,rfl,k⟩ := (all y).mp h
    exact (f.preserves _).symm.trans ((congrArg B.report k).trans (g.preserves _))

theorem empty_report :
    let f := constant (H:=Views.secret) Views.unit true
    let g := constant (H:=Views.secret) Views.unit false
    (agreeing f g).guest () = true ∧ (reachable f g).guest () = false ∧
    (agreeing f g).owner () = false ∧ reached.has Views.secret := by
  exact ⟨rfl,rfl,rfl,fun _ => ⟨true,rfl⟩⟩

theorem absence_required (a : Batch 2) :
    Fast reached a 2 1 ∧ ¬ Formats.Complete reached ∧ ¬ Elementary (frame reached) := by
  have h : reached.has (file (indexed 2)) := fun z => ⟨(z,true),rfl⟩
  obtain ⟨v,i,b⟩ := indexed_ok a
  have k : Fast reached a 2 1 := ⟨oneCall,v,i,b,_,h,⟨original⟩⟩
  have m : ¬ Formats.Complete reached := by
    intro p
    obtain ⟨T,t,⟨j⟩⟩ := p guestOnly
    obtain ⟨x,_⟩ := t (j.back.guest ())
    exact Fin.elim0 (j.to.owner x)
  exact ⟨k,m,fun g => m ((cost_structure (by decide) k).mp g)⟩

end Catena.Audit.Geometry
