import TablePairs

/-! Exactly one restriction is active. Each of the remaining
    operations can still be carried out for every pair of interfaces. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions.Models

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {k : Key}


variable {X Y : Marked}

def service (k : Key) : Display (frameFor k) Formats.all where
  form X := ⟨X.base,trivial⟩
  observe p := p.val
  unitProgram _ := rfl
  link _ _ := rfl

theorem observes (k : Key) : (service k).Detects :=
  fun _ _ h w => unique (Views.ext h w)

theorem offers (k : Key) : (service k).Covers :=
  fun A => ⟨plain A.val,⟨Comparison.identity _⟩⟩

theorem boot (k : Key) (h : k ≠ .start) : Allows (service k) .start := by
  intro X Y r
  let p : Move (Marked.base X) (Marked.base Y) := reset r
  have e := constant (A:=Marked.base X) (B:=Marked.base Y) r
  refine ⟨⟨p,?_⟩⟩
  change Marked at X Y
  change Ready X.base Y.base at r
  cases k
  · exact (h rfl).elim
  · intro x y _
    change Y.connection (Y.base.report ((reset r).owner x)) (Y.base.report ((reset r).owner y))
    erw [e.1 x y]
    exact Y.shared _
  · intro u v _
    change Y.quiet ((reset r).guest u) ((reset r).guest v)
    erw [e.2 u v]
    exact Y.equal _
  · intro x y _
    change Y.tied ((reset r).owner x) ((reset r).owner y)
    erw [e.1 x y]
    exact Y.refl _

theorem reroute (p : Arrow k X Y) (h : k ≠ .group)
    (x : X.base.owner.val) (y : Y.base.owner.val) :
    Respects k X Y (group p.val x y) := by
  have law := p.law
  cases k
  · exact law
  · exact (h rfl).elim
  · intro u v t
    by_cases e : u = v
    · subst v; exact Y.equal _
    obtain ⟨a,b⟩ := X.empty _ _ t e
    have c := Ne.symm (a x)
    have d := Ne.symm (b x)
    simp only [group,ite_eq_right c,ite_eq_right d]
    exact law u v t
  · intro a b t
    have eq := X.safe a b t
    simp only [group,eq]
    split
    · exact Y.refl _
    · exact law a b t

theorem unattached (p : Arrow k X Y) (h : k ≠ .vacant)
    (u : X.base.guest.val) (b : Y.base.guest.val) (a : first X.base u = none) :
    Respects k X Y (vacant p.val u b a) := by
  have law := p.law
  cases k
  · exact law
  · exact law
  · exact (h rfl).elim
  · exact law

theorem adjust (p : Arrow k X Y) (h : k ≠ .detail)
    (x : X.base.owner.val) (y : Y.base.owner.val)
    (a : Y.base.report y = p.val.guest (X.base.report x)) :
    Respects k X Y (detail p.val x y a) := by
  have law := p.law
  cases k
  · exact law
  · intro i j t
    have e := law i j t
    unfold linked at e ⊢
    rw [Move.preserves,Move.preserves] at e ⊢
    exact e
  · exact law
  · exact (h rfl).elim

theorem remaining (k i : Key) (e : k ≠ i) : Allows (service k) i := by
  cases i
  · exact boot k e
  · exact fun {X Y} p x y => ⟨⟨_,reroute p e x y⟩,rfl⟩
  · exact fun {X Y} p u b h => ⟨⟨_,unattached p e u b h⟩,rfl⟩
  · exact fun {X Y} p x y h => ⟨⟨_,adjust p e x y h⟩,rfl⟩

end Catena.Instructions.Models
