import TableFilter

/-! Four restrictions on the same finite formats. Each service
    enforces just one. A mark constrains which observations an
    implementation can realize between two named interfaces. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions.Models

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {k : Key}


def Gap (A : Site) (u : A.guest.val) := ∀ i, A.report i ≠ u

structure Marked where
  base : Site
  live : Prop
  connection : base.guest.val → base.guest.val → Prop
  shared : ∀ u, connection u u
  quiet : base.guest.val → base.guest.val → Prop
  equal : ∀ u, quiet u u
  empty : ∀ u v, quiet u v → u ≠ v → Gap base u ∧ Gap base v
  tied : base.owner.val → base.owner.val → Prop
  refl : ∀ a, tied a a
  safe : ∀ x y, tied x y → base.report x = base.report y

def plain (A : Site) : Marked where
  base := A
  live := False
  connection := Eq
  shared _ := rfl
  quiet := Eq
  equal _ := rfl
  empty _ _ h e := (e h).elim
  tied := Eq
  refl _ := rfl
  safe _ _ := congrArg A.report

def marked (A : Site) : Marked where
  base := A
  live := True
  connection := fun _ _ => True
  shared _ := trivial
  quiet u v := u = v ∨ Gap A u ∧ Gap A v
  equal _ := .inl rfl
  empty _ _ h e := h.resolve_left e
  tied x y := A.report x = A.report y
  refl _ := rfl
  safe _ _ h := h

variable {X Y Z : Marked}

def linked (X : Marked) (x y : X.base.owner.val) :=
  X.connection (X.base.report x) (X.base.report y)

def Respects (k : Key) (X Y : Marked) (p : Move X.base Y.base) : Prop :=
  match k with
  | .start => X.live → Y.live
  | .group => ∀ x y, linked X x y → linked Y (p.owner x) (p.owner y)
  | .vacant => ∀ u v, X.quiet u v → Y.quiet (p.guest u) (p.guest v)
  | .detail => ∀ x y, X.tied x y → Y.tied (p.owner x) (p.owner y)

theorem open_source (k : Key) (Y : Marked) (p : Move A Y.base) :
    Respects k (plain A) Y p := by
  cases k
  · exact False.elim
  · intro x y h
    unfold linked
    have e : A.report x = A.report y := h
    change Y.connection (Y.base.report (p.owner x)) (Y.base.report (p.owner y))
    erw [p.preserves,p.preserves,e]
    exact Y.shared _
  · intro u v h
    change u = v at h
    exact h ▸ Y.equal (p.guest u)
  · intro x y h
    change x = y at h
    exact h ▸ Y.refl (p.owner x)

end Catena.Instructions.Models
