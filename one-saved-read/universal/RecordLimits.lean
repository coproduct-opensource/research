import SilentReports
import PreserveTruth

/-! Exact recordings suffice for arbitrary matching sessions.
    Neither an offline evaluator nor a hidden bit is needed. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

theorem Log.lift (f g : Move A B) (m : Move D A) (s : Log f g m)
    (x : Move X A) (e : model.comp x f = model.comp x g) :
    ∃ l : Move X D, model.comp l m = x := by
  apply (covered m s.mono x).mp
  exact ⟨fun i => (member_iff (A:=D.owner) (X:=A.owner) m.owner _).mpr
    ((s.owners _).mpr (congrArg (fun p : Move X B => p.owner i) e)),
    fun i => (member_iff (A:=D.guest) (X:=A.guest) m.guest _).mpr
    ((s.guests _).mpr (congrArg (fun p : Move X B => p.guest i) e))⟩

theorem Log.sound (f g : Move A B) (m : Move D A) (s : Log f g m) :
    model.comp m f = model.comp m g :=
  Views.ext (fun i => (s.owners _).mp ⟨i,rfl⟩) (fun i => (s.guests _).mp ⟨i,rfl⟩)

theorem reconciles (r : Reconcile K) : AllMatches (frame K) := by
  intro A B D f g
  let a := model.comp (model.first A.val B.val) f
  let b := model.comp (model.second A.val B.val) g
  obtain ⟨M,p,m,s⟩ := r (K.join A.property B.property) D.property a b
  refine ⟨⟨M,p⟩,model.comp m (model.first _ _),model.comp m (model.second _ _),
    s.sound a b m,?_,?_⟩
  · intro T x y e
    obtain ⟨l,q⟩ := s.lift a b m (model.pack x y) e
    exact ⟨l,congrArg (fun z : Move T.val (pair A.val B.val) =>
      model.comp z (model.first _ _)) q,
      congrArg (fun z : Move T.val (pair A.val B.val) =>
      model.comp z (model.second _ _)) q⟩
  · intro T l j e k
    exact s.mono (X:=T.val) l j (pair_ext (C:=model)
      (A:=A.val) (B:=B.val) e k)

theorem weaker (a : Probe K) :
    PortableJoins (frame K) ↔ Reconcile K :=
  interoperability_iff.trans ⟨records_forced a,reconciles⟩

theorem no_offline :
    PortableJoins (frame separated) ∧ ¬Offline (frame separated) :=
  let u : PortableJoins (frame separated) := interoperability_iff.mpr (reconciles without_private.2.2.1)
  ⟨u,fun h => without_private.2.2.2.2 (fundamental.mp ⟨u,h⟩)⟩

universe u v
variable {C : Frame.{u,v}} (F : Comparison.Interpretation C (frame K))

include F in
theorem exact_interface (v : K.has (visible bit)) :
    PortableJoins C ∧ Offline C ↔ Reconcile K ∧ (Flat K ∨ Private K) :=
  fundamental.trans ((Comparison.invariant F).trans (two_view v))

include F in
theorem exact_gap (v : K.has (visible bit)) (a : K.has A)
    (y : A.guest.val) (gap : ∀ x, A.report x ≠ y) :
    (PortableJoins C ∧ Offline C ↔ Reconcile K ∧ Private K) ∧
    (Elementary C ↔ Complete K) :=
  ⟨fundamental.trans ((Comparison.invariant F).trans (gap_threshold v a y gap).1),
   (Comparison.invariant F).trans (gap_threshold v a y gap).2⟩

end Catena.Universal.Views.Formats
