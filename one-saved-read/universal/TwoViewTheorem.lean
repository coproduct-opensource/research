import OpenReports

/-! Classification with a public bit. The interface may omit
    every pure guest format. The proof inspects finite data only. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

theorem private_not_flat (p : Private K) (u : Flat K) : False := by
  obtain ⟨A,a,x,y,d,e⟩ := p
  exact d ((u a).separated e)

theorem no_probe_flat (v : K.has (visible bit)) (h : Elementary (frame K))
    (p : NoProbe K) : Flat K := by
  obtain ⟨t⟩ := h.truth
  exact fun a => ⟨transparent v t p a,total v t p a⟩

theorem record_dichotomy (v : K.has (visible bit)) (h : Elementary (frame K)) :
    Reconcile K ∧ (Flat K ∨ Private K) := by
  rcases decide_probe h with q|p
  · obtain ⟨a⟩ := q
    exact ⟨records_forced a h.matchesAll,Or.inr (private_forced a h)⟩
  · have f : Flat K := no_probe_flat v h p
    exact ⟨flat_forced f h.matchesAll,Or.inl f⟩

/-- A necessary and sufficient client contract for elementary
    structure across all full two-view menus with a public bit. -/
theorem two_view (v : K.has (visible bit)) :
    Elementary (frame K) ↔ Reconcile K ∧ (Flat K ∨ Private K) := by
  refine ⟨record_dichotomy v,?_⟩
  rintro ⟨r,u|p⟩
  · exact Comparison.elementary (asFinite v u r) finite_topos
  · exact rich K (generate v r p)

/-- The two possibilities are mutually exclusive and give the exact
    semantics under the specified interpretation of both views. -/
theorem classify (v : K.has (visible bit)) (h : Elementary (frame K)) :
    (Flat K ∧ ¬Private K ∧ (∀ C, Stores K (visible C)) ∧
      Nonempty (Comparison.Interpretation (frame K) finite)) ∨
    (Private K ∧ ¬Flat K ∧ Complete K ∧
      Nonempty (Comparison.Interpretation (frame K) model)) := by
  obtain ⟨r,case⟩ := record_dichotomy v h
  rcases case with u|p
  · exact Or.inl ⟨u,fun q => private_not_flat q u,flat_complete v u r,⟨asFinite v u r⟩⟩
  · have g := generate v r p
    exact Or.inr ⟨p,private_not_flat p,g,⟨meaning K g⟩⟩

/-- A single public report with no corresponding private input
    rules out the entire one-view branch, even in a mixed format. -/
theorem gap_threshold (v : K.has (visible bit)) (a : K.has A)
    (y : A.guest.val) (gap : ∀ x, A.report x ≠ y) :
    (Elementary (frame K) ↔ Reconcile K ∧ Private K) ∧
    (Elementary (frame K) ↔ Complete K) := by
  have forward (h : Elementary (frame K)) : Reconcile K ∧ Private K := by
    obtain ⟨r,u|p⟩ := record_dichotomy v h
    · obtain ⟨x,e⟩ := (u a).total y
      exact False.elim (gap x e)
    · exact ⟨r,p⟩
  exact ⟨⟨forward,fun h => rich K (generate v h.1 h.2)⟩,
    ⟨fun h => generate v (forward h).1 (forward h).2,rich K⟩⟩

end Catena.Universal.Views.Formats
