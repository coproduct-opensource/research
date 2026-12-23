import FilterPairing

/-! The same physical naming of input and output supports every
    demand and veto program. Observation at both views determines a
    unique implementation arrow, not the syntax used to present it. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
universe u v

variable {C : Frame.{u,v}} {K : Kit} {A B : Site} {n k b : Nat}

def read (P : Presenter C K) {X Y : C.Obj}
    (i : Iso (C:=model) (P.form X).val A)
    (j : Iso (C:=model) (P.form Y).val B)
    (p : C.Term X Y) : Move A B := model.comp (model.comp i.back (P.observe p)) j.to

def Installs (P : Presenter C K) (A B : Site) :=
  ∃ X Y, ∃ i : Iso (C:=model) (P.form X).val A,
    ∃ j : Iso (C:=model) (P.form Y).val B,
    ∀ m : Move A B, ∃ p : C.Term X Y, read P i j p = m ∧
      ∀ q, read P i j q = m → q = p

theorem lift_tables (P : Presenter C K) (h : Represents P) (A B : Site) :
    Installs P A B := by
  obtain ⟨X,⟨i⟩⟩ := h A
  obtain ⟨Y,⟨j⟩⟩ := h B
  refine ⟨X,Y,i,j,fun m => ?_⟩
  let t := model.comp i.to (model.comp m j.back)
  obtain ⟨p,e⟩ := (Formats.present P).full (X:=X) (Y:=Y) t
  change P.observe p = t at e
  have ok : read P i j p = m := by
    unfold read
    erw [e]
    unfold t
    erw [← model.assoc i.back,i.returnTrip,model.left,model.assoc,j.returnTrip,model.right]
  refine ⟨p,ok,?_⟩
  intro q u
  apply (Formats.present P).faithful
  change P.observe q = P.observe p
  have same : model.comp i.back (P.observe q) = model.comp i.back (P.observe p) :=
    Comparison.cancel_right (C:=model) j (u.trans ok.symm)
  have w := congrArg (model.comp i.to) same
  erw [← model.assoc,i.retrace,model.left,← model.assoc,i.retrace,model.left] at w
  exact w

theorem installs_iff (P : Presenter C K) :
    (∀ A B, Installs P A B) ↔ Represents P := by
  refine ⟨?_,lift_tables P⟩
  intro h X
  obtain ⟨A,_,i,_⟩ := h X X
  exact ⟨A,⟨i⟩⟩

/-- All sizes share a single interpretation. Its maps include the
    public demand table and every prefix-dependent refusal test. -/
theorem installs_everywhere (P : Presenter C K)
    (g : b < n) (a : Batch n) (k : Nat) :
    Service K a k b ↔ (∀ A B, Installs P A B) ∧ n ≤ k*b :=
  (presentation P g a k).trans (and_congr (installs_iff P).symm Iff.rfl)

theorem bootstrap (seed : Batch 2) (K : Kit) :
    Service K seed 2 1 ↔
    ∀ (m : Nat) (jobs : Batch m) (k b : Nat), b < m →
      (Service K jobs k b ↔ m ≤ k*b) := by
  constructor
  · intro h m jobs k b g
    have f := (complete_from_service (by decide) h).1
    exact (service_threshold g jobs k K).trans ⟨And.right,fun t => ⟨f,t⟩⟩
  · intro h
    exact (h _ seed 2 1 (by decide)).mpr (by decide)

theorem universal_review (P : Presenter C K) {a : Batch n}
    (g : b < n) (h : Service K a k b) {m : Nat} (jobs : Batch m)
    (c : Terms m) (s : Plan m) :
    Elementary C ∧ PortableJoins C ∧ Offline C ∧
    Nonempty (Comparison.Interpretation C model) ∧
    ¬Nonempty (Comparison.Interpretation C Finite.finite) ∧
    Installs P (file s) (tickets (questions m)) ∧
    (s ∈ candidates c ↔ Form s ∧ Clear c s ∧
      (∀ w, Within (pay c.price (tape s w)) (c.limit w)) ∧
      ∀ w v i, c.privatePair w v i = true → Hidden s w v i) ∧
    (∀ d, Meets jobs c d → ∃ t ∈ candidates c, Refines t d ∧ AtMost c.price (Audit.compile t) d) ∧
    (∀ t ∈ candidates c, Optimal jobs c (Audit.compile t)) := by
  have full := (complete_from_service g h).1
  let f := Comparison.through (Formats.present P) (meaning K full)
  have e := Comparison.elementary f Views.elementary
  have v := (installs_everywhere P g a k).mp h
  exact ⟨e,(fundamental.mpr e).1,(fundamental.mpr e).2,⟨f⟩,no_single_view P g h,
    v.1 _ _,decision _ _,(frontier jobs c).1,(frontier jobs c).2.1⟩

end Catena.Audit.Geometry
