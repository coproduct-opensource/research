import ScopeAuthentic

/-! The comparison assumes one recorded saving, with no uniform
    probe bound. Within that class, the single filter, the two
    client tasks, elementary structure and universal table coverage
    imply one another. A sufficiently fast isolated run alone cannot
    establish the conclusion. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Universal Universal.Views Universal.Views.Formats
open Audit.Geometry
universe u v
variable {C : Frame.{u,v}} {K : Kit}

def Saved (K : Kit) (a : Audit.Batch n) :=
  ∃ d, Audit.Correct a d ∧ Saving d ∧ Audit.Geometry.Recorded K d

theorem distinctions (v : Saved K a) :
    Formats.Private K ∧ Recordable K (visible Finite.bit) := by
  obtain ⟨d,h,g,H,b,⟨l⟩⟩ := v
  let i : Fin n := ⟨1,at_least_two h g⟩
  obtain ⟨j,e⟩ := different h g i
  have m : H.report (l.save (i,true)) ≠ H.report (l.save (j,true)) :=
    fun q => e ((l.shows _ _).mp q)
  exact ⟨⟨H,b,_,_,l.remembers i,(l.shows _ _).mpr rfl⟩,
    ⟨H,b,publicPair H (l.save (i,true)) (l.save (j,true)),(monic_iff _).mpr
      ⟨two_values (fun q => m (congrArg H.report q)),two_values m⟩⟩⟩

theorem forced (P : Presenter C K) (v : Saved K a) :
    Pilot K a ↔ Elementary C := by
  obtain ⟨p,q⟩ := distinctions v
  obtain ⟨d,h,g,_⟩ := v
  have e : Pilot K a ↔ Formats.Complete K := (one_saving _ _).trans
    ⟨And.left,fun k => ⟨k,at_least_two h g⟩⟩
  exact e.trans ((Iff.intro (collapse_named q p) (rich K)).symm.trans
    (Comparison.invariant (Formats.present P)).symm)

theorem necessary (P : Presenter C K) (a : Audit.Batch n) :
    Pilot K a ↔ Saved K a ∧ Elementary C := by
  constructor
  · intro h
    have v : Saved K a := by
      obtain ⟨d,u,x,H,y,l,_⟩ := h
      exact ⟨d,u,x,H,y,⟨l⟩⟩
    exact ⟨v,(forced P v).mp h⟩
  · exact fun ⟨v,k⟩ => (forced P v).mpr k

theorem threshold (P : Presenter C K) (v : Saved K a) :
    (Pilot K a ↔ Reconcile K) ∧ (Pilot K a ↔ Elementary C) ∧
    (Pilot K a ↔ PortableJoins C ∧ Offline C) ∧
    (Pilot K a ↔ ∀ A B, Installs P A B) ∧
    (Pilot K a ↔ Nonempty (Comparison.Interpretation C model)) := by
  have w := forced P v
  obtain ⟨d,h,g,stored⟩ := v
  have f : Pilot K a ↔ Formats.Complete K := (one_saving _ _).trans
    ⟨And.left,fun k => ⟨k,at_least_two h g⟩⟩
  refine ⟨⟨fun u => Audit.Geometry.recovered (f.mp u),?_⟩,w,w.trans Universal.fundamental.symm,
    f.trans ((represented P).symm.trans (installs_iff P).symm),?_,?_⟩
  · intro k
    obtain ⟨H,y,⟨l⟩⟩ := stored
    let i : Fin n := ⟨1,at_least_two h g⟩
    exact ⟨d,h,g,H,y,l,i,fun _ x t => k x y t _⟩
  · exact fun z => ⟨Comparison.through (Formats.present P) (Formats.meaning K (f.mp z))⟩
  · rintro ⟨e⟩
    exact w.mpr (Comparison.elementary e Views.elementary)

end Catena.Custody
