import ReportProbe
import RecordImage

/-! The confidential decision threshold. Injective encodings
    need only finite lists of binary tests and pairing. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

def Recordable (K : Kit) (X : Site) :=
  ∃ A, K.has A ∧ ∃ f : Move X A, Monic (C:=model) f

theorem separate_owner (h : Private K) (xs : List X.owner.val) :
    ∃ A, K.has A ∧ ∃ f : Move X A, ∀ x ∈ xs, ∀ y, f.owner x = f.owner y → x = y := by
  obtain ⟨H,p,a,b,d,e⟩ := h
  induction xs with
  | nil => exact ⟨unit,K.blank,model.forget X,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨A,u,f,i⟩ := ih
    let w := tell (A:=X) H a b e (fun y => decide (x = y))
    refine ⟨pair H A,K.join p u,model.pack w f,?_⟩
    intro z hz y q
    rcases List.mem_cons.mp hz with rfl|m
    · have eq : (if decide (z = z) then a else b) = if decide (z = y) then a else b :=
        congrArg Prod.fst q
      rw [ite_eq_left (decide_eq_true rfl)] at eq
      split at eq
      · exact of_decide_eq_true (by assumption)
      · contradiction
    · exact i z m y (congrArg Prod.snd q)

theorem separate_guest (v : K.has (visible bit)) (ys : List X.guest.val) :
    ∃ B, K.has B ∧ ∃ f : Move X B, ∀ x ∈ ys, ∀ y, f.guest x = f.guest y → x = y := by
  induction ys with
  | nil => exact ⟨unit,K.blank,model.forget X,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x ys ih =>
    obtain ⟨B,u,f,j⟩ := ih
    let w := showPublic (A:=X) (fun y => decide (x = y))
    refine ⟨pair (visible bit) B,K.join v u,model.pack w f,?_⟩
    intro z hz y q
    rcases List.mem_cons.mp hz with rfl|m
    · have eq : decide (z = z) = decide (z = y) := congrArg Prod.fst q
      exact of_decide_eq_true (eq.symm.trans (decide_eq_true rfl))
    · exact j z m y (congrArg Prod.snd q)

theorem encode (h : Private K) (v : K.has (visible bit)) (X : Site) : Recordable K X := by
  obtain ⟨A,u,f,i⟩ := separate_owner (X:=X) h X.owner.values
  obtain ⟨B,w,g,j⟩ := separate_guest (X:=X) v X.guest.values
  refine ⟨pair A B,K.join u w,model.pack f g,(monic_iff _).mpr ⟨?_,?_⟩⟩
  · exact fun x y q => i x (X.owner.member x) y (congrArg Prod.fst q)
  · exact fun x y q => j x (X.guest.member x) y (congrArg Prod.snd q)

theorem generate (v : K.has (visible bit)) (r : Reconcile K) (h : Private K) : Complete K := by
  intro X
  obtain ⟨A,u,n,i⟩ := encode h v X
  exact store_image r v h u i

/-- For every menu with the two probes and a visible bit, exact
    matching and one confidential choice are jointly necessary and
    sufficient. No closure under isomorphisms is assumed. -/
theorem threshold (a : Probe K) (v : K.has (visible bit)) :
    Elementary (frame K) ↔ Reconcile K ∧ Private K :=
  ⟨fun h => ⟨records_forced a h.matchesAll,private_forced a h⟩,
   fun h => rich K (generate v h.1 h.2)⟩

theorem exhaustive (a : Probe K) (v : K.has (visible bit)) :
    Elementary (frame K) ↔ Complete K :=
  ⟨fun h => generate v (records_forced a h.matchesAll) (private_forced a h),rich K⟩

end Catena.Universal.Views.Formats
