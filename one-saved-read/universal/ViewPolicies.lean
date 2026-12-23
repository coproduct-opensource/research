import ViewJoins
import FinitePolicies

/-! Finite contextual truth. A private success must remain
    possible in the guest view. Guest success need not lift back. -/
set_option backward.match.sparseCases false
namespace Catena.Universal.Views

open Finite
variable {A B D X Y Z T : Site}


structure Mask (A : Site) where
  owner : A.owner.val → Bool
  guest : A.guest.val → Bool
  down : ∀ a, owner a = true → guest (A.report a) = true

def accepted (p : Mask A) : Site where
  owner := Finite.filter A.owner p.owner
  guest := Finite.filter A.guest p.guest
  report a := ⟨A.report a.val,p.down _ a.property⟩

def inclusion (p : Mask A) : Move (accepted p) A :=
  ⟨Subtype.val,Subtype.val,fun _ => rfl⟩

def Holds (p : Mask A) (x : Move T A) :=
  (∀ i, p.owner (x.owner i) = true) ∧ ∀ i, p.guest (x.guest i) = true

def test (p : Mask A) : Test (C:=model) A where
  accepts x := Holds p x
  support := by
    refine ⟨accepted p,inclusion p,(monic_iff _).mpr ⟨fun _ _ => Subtype.ext,fun _ _ => Subtype.ext⟩,?_⟩
    intro T x
    constructor
    · rintro ⟨l,r⟩
      exact ⟨⟨fun i => ⟨x.owner i,l i⟩,fun j => ⟨x.guest j,r j⟩,
        fun i => Subtype.ext (x.preserves i)⟩,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨fun i => (t.owner i).property,fun i => (t.guest i).property⟩

def compile (m : Move A X) : Mask X where
  owner := member (A:=A.owner) (X:=X.owner) m.owner
  guest := member (A:=A.guest) (X:=X.guest) m.guest
  down := by
    intro x ok
    obtain ⟨a,rfl⟩ := (member_iff (A:=A.owner) (X:=X.owner) _ _).mp ok
    exact (member_iff (A:=A.guest) (X:=X.guest) _ _).mpr ⟨A.report a,(m.preserves a).symm⟩

theorem covered (m : Move A X) (i : Monic (C:=model) m) (x : Move T X) :
    Holds (compile m) x ↔ ∃ t : Move T A, model.comp t m = x := by
  constructor
  · rintro ⟨l,r⟩
    let a t := recover (A:=A.owner) (X:=X.owner) m.owner (x.owner t) (l t)
    let b t := recover (A:=A.guest) (X:=X.guest) m.guest (x.guest t) (r t)
    have natural (t) : A.report (a t).val = (b (T.report t)).val := by
      apply public_mono m i
      rw [← m.preserves,(a t).property,x.preserves,(b _).property]
    exact ⟨⟨fun t => (a t).val,fun t => (b t).val,natural⟩,
      ext (fun t => (a t).property) (fun t => (b t).property)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨fun j => (member_iff (A:=A.owner) (X:=X.owner) _ _).mpr ⟨t.owner j,rfl⟩,
      fun j => (member_iff (A:=A.guest) (X:=X.guest) _ _).mpr ⟨t.guest j,rfl⟩⟩

theorem all_masks (p : Test (C:=model) X) :
    ∃ q : Mask X, ∀ {T : Site} (x : Move T X), Holds q x ↔ p.accepts (T:=T) x := by
  obtain ⟨A,m,i,h⟩ := p.support
  exact ⟨compile m,fun x => (covered m i x).trans (h _).symm⟩

def unknown : Mask unit := ⟨fun _ => false,fun _ => true,fun _ e => False.elim (Bool.noConfusion e)⟩

/-- No stable test can answer exactly the Boolean complement on both views. -/
theorem no_complement :
    ¬ ∃ p : Mask unit, (∀ x, p.owner x = !(unknown.owner x)) ∧
      ∀ y, p.guest y = !(unknown.guest y) := by
  rintro ⟨p,a,b⟩
  exact Bool.noConfusion ((b ()).symm.trans (p.down () (a ())))

end Catena.Universal.Views
