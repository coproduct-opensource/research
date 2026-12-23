import TableClosures

/-! A faithful observation can turn a single one-way change of
    interface into an obstruction to any truth classifier. Equality
    of the underlying finite tables is insufficient to reverse it. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions.Models

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {k : Key}


variable {X Y : Marked}

theorem filters (k : Key) (Y : Marked) (a : Y.base.owner.val) :
    Selects (service k) Y a := by
  have full : Formats.Complete Formats.all := fun T => ⟨T,trivial,⟨Comparison.identity _⟩⟩
  intro X p
  have r : Reconcile Formats.all := Audit.Geometry.recovered full
  obtain ⟨D,_,m,h⟩ := r (A:=Marked.base X) (B:=Y.base) trivial trivial
    (Arrow.val p) (Audit.Geometry.constant (Marked.base X) a)
  exact ⟨plain D,⟨m,open_source _ _ m⟩,h⟩

def tie (k : Key) (A : Site) : Arrow k (plain A) (marked A) :=
  ⟨model.ident _,open_source k _ _⟩

theorem tie_monic (k : Key) (A : Site) : Monic (C:=frameFor k) (tie k A) :=
  fun {Z} _ _ e => unique (congrArg (fun p : Arrow k Z (marked A) => p.val) e)

theorem tie_epic (k : Key) (A : Site) (p q : Arrow k (marked A) Y)
    (h : connect (tie k A) p = connect (tie k A) q) : p = q :=
  unique (congrArg (fun r : Arrow k (plain A) Y => r.val) h)

theorem reversible (k : Key) (A : Site) (t : Truth (frameFor k)) :
    ∃ p : Arrow k (marked A) (plain A), p.val = model.ident A := by
  obtain ⟨l,r,e⟩ := lift_test t (tie k A) (tie_monic k A)
  have test := (e (tie k A)).mpr ⟨(frameFor k).ident _,rfl⟩
  have eq := tie_epic k A l r test
  obtain ⟨p,f⟩ := (e ((frameFor k).ident (marked A))).mp (by rw [eq])
  exact ⟨p,congrArg Arrow.val f⟩

/-- A display can force equality on inputs, even after a change
    of naming at both views. -/
structure Sample (A : Site) where
  i : A.owner.val
  j : A.owner.val
  r : A.owner.val
  diff : A.report i ≠ A.report j
  same : A.report i = A.report r
  apart : i ≠ r
  a : A.guest.val
  b : A.guest.val
  left : Gap A a
  right : Gap A b
  separate : a ≠ b

theorem impossible (s : Sample A) (p : Arrow k (marked A) (plain B)) :
    ¬ Monic (C:=model) (A:=A) (B:=B) p.val := by
  intro h
  have t := p.law
  cases k
  · exact t trivial
  · have e : B.report (p.val.owner s.i) = B.report (p.val.owner s.j) := t _ _ trivial
    erw [p.val.preserves,p.val.preserves] at e
    exact s.diff (public_mono p.val h e)
  · have e : p.val.guest s.a = p.val.guest s.b := t _ _ (.inr ⟨s.left,s.right⟩)
    exact s.separate (public_mono p.val h e)
  · have e : p.val.owner s.i = p.val.owner s.r := t _ _ s.same
    exact s.apart (private_mono p.val h e)

theorem no_classifier (s : Sample A) (k : Key) :
    ¬ Nonempty (Truth (frameFor k)) := by
  rintro ⟨o⟩
  obtain ⟨p,e⟩ := reversible k A o
  exact impossible s p (by erw [e]; exact ident_monic (C:=model) _)

end Catena.Instructions.Models
