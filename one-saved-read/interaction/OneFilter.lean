import ReviewSaturate

/-! Conditioned on one recorded review with a strict probe budget,
    a single equality-filter task is equivalent to the full service
    specification. All statements use the fixed observation semantics. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {n k b : Nat} {K : Kit} {a : Batch n}

theorem bit_stored (h : AllMatches (frame K)) (v : Recordable K (visible Finite.bit)) :
    Stores K (visible Finite.bit) := by
  obtain ⟨H,m,f,i⟩ := v
  let test (z : H.guest.val) := decide (z = f.guest true)
  let r := showPublic (A:=H) test
  have d : f.guest false ≠ f.guest true := fun e =>
    Bool.noConfusion (public_mono f i e)
  have t (u : Bool) : test (f.guest u) = u := by
    cases u
    · exact decide_eq_false d
    · exact decide_eq_true rfl
  have left (u : Bool) : test (H.report (f.owner u)) = u :=
    (congrArg test (f.preserves u)).trans (t u)
  exact split_range h m f r (Views.ext left t)

theorem collapse_named (v : Recordable K (visible Finite.bit))
    (p : Formats.Private K) (h : Elementary (frame K)) : Formats.Complete K := by
  have vis : (renamed K).has (visible Finite.bit) := bit_stored h.matchesAll v
  have e := (Comparison.invariant (inclusion K)).mp h
  obtain ⟨H,u,x,y,d,j⟩ := p
  exact dename (generate vis ((two_view vis).mp e).1 ⟨H,names u,x,y,d,j⟩)

theorem cost_structure (g : b < n) (u : Fast K a k b) :
    Elementary (frame K) ↔ Formats.Complete K := by
  obtain ⟨_,r,_,l,w⟩ := u
  have bits := both_bits r l g w
  exact ⟨collapse_named bits.2 bits.1,rich K⟩

universe u v
variable {C : Frame.{u,v}} (P : Presenter C K)

/-- Full two-view coverage through this implementation's own
    readout. The names of formats and programs remain arbitrary. -/
def Represents (P : Presenter C K) :=
  ∀ T, ∃ X, Nonempty (Iso (C:=model) (P.form X).val T)

theorem represented (P : Presenter C K) :
    Represents P ↔ Formats.Complete K := by
  constructor
  · intro h T
    obtain ⟨X,i⟩ := h T
    exact ⟨_,(P.form X).property,i⟩
  · intro h
    exact (Comparison.through (Formats.present P) (meaning K h)).represents

theorem presentation (P : Presenter C K) (g : b < n) (a : Batch n) (k : Nat) :
    Service K a k b ↔ Represents P ∧ n ≤ k*b :=
  (service_threshold g a k K).trans (and_congr (represented P).symm Iff.rfl)

theorem criterion (P : Presenter C K) (g : b < n) (t : Fast K a k b) :
    (Service K a k b ↔ Reconcile K) ∧
    (Service K a k b ↔ Elementary C) ∧
    (Service K a k b ↔ PortableJoins C ∧ Offline C) ∧
    (Service K a k b ↔ Nonempty (Comparison.Interpretation C model)) := by
  have cap : n ≤ k*b := by
    obtain ⟨_,h,l,u,_⟩ := t
    exact capacity h l u
  have equivalence : Service K a k b ↔ Formats.Complete K :=
    (service_threshold g a k K).trans ⟨And.left,fun h => ⟨h,cap⟩⟩
  have elementary : Service K a k b ↔ Elementary C :=
    equivalence.trans ((cost_structure g t).symm.trans (Comparison.invariant (Formats.present P)).symm)
  refine ⟨⟨fun h => recovered (equivalence.mp h),fun r =>
    (service_threshold g a k K).mpr ((pressure g a k K).mp ⟨r,t⟩)⟩,
    elementary,elementary.trans fundamental.symm,?_,?_⟩
  · exact fun h => ⟨Comparison.through (Formats.present P) (meaning K (equivalence.mp h))⟩
  · rintro ⟨f⟩
    exact elementary.mpr (Comparison.elementary f Views.elementary)

theorem no_single_view (P : Presenter C K) (g : b < n) (h : Service K a k b) :
    ¬ Nonempty (Comparison.Interpretation C Finite.finite) := by
  rintro ⟨f⟩
  have full := ((service_threshold g a k K).mp h).1
  exact distinct (Comparison.through (Formats.present P) (meaning K full)) f

end Catena.Audit.Geometry
