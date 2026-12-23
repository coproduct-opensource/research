import ViewPolicies

/-! Compile private tickets with two compatible decision columns.
    Restriction releases only the guest column. Both columns must
    be observed to compare two full tickets. -/
set_option backward.match.sparseCases false
namespace Catena.Universal.Views

open Finite
variable {A B D X Y Z T : Site}


def columns (A : Site) := both (policies A.owner) (policies A.guest)

def consistent (A : Site) (p : (columns A).val) :=
  A.owner.values.all fun a => !(p.1 a) || p.2 (A.report a)

theorem consistent_iff (A : Site) (p : (columns A).val) :
    consistent A p = true ↔ ∀ a, p.1 a = true → p.2 (A.report a) = true := by
  rw [consistent,List.all_eq_true]
  constructor
  · intro h a yes
    have k := h a (A.owner.member a)
    rw [yes] at k
    exact k
  · intro h a _
    cases e : p.1 a
    · rfl
    · exact h a e

def tickets (A : Site) : Site where
  owner := Finite.filter (columns A) (consistent A)
  guest := policies A.guest
  report p := p.val.2

def gate (A : Site) : Mask (pair (tickets A) A) where
  owner x := x.1.val.1 x.2
  guest y := y.1 y.2
  down x := (consistent_iff A _).mp x.1.property x.2

def issue (p : Mask (pair X A)) : Move X (tickets A) where
  owner x := ⟨(fun a => p.owner (x,a),fun b => p.guest (X.report x,b)),
    (consistent_iff A _).mpr (fun a => p.down (x,a))⟩
  guest x b := p.guest (x,b)
  preserves _ := rfl

theorem decides (p : Mask (pair X A)) (x : Move T X) (a : Move T A) :
    Holds (gate A) (model.pack (model.comp x (issue p)) a) ↔ Holds p (model.pack x a) := Iff.rfl

theorem guest_observation (f : Move X (tickets A)) (x : X.guest.val) (a : A.guest.val) :
    Holds (gate A) (model.pack (model.comp (atGuest x) f) (atGuest a)) ↔ f.guest x a = true :=
  ⟨fun h => h.2 (),fun h => ⟨fun i => Fin.elim0 i,fun _ => h⟩⟩

theorem owner_observation (f : Move X (tickets A)) (x : X.owner.val) (a : A.owner.val) :
    Holds (gate A) (model.pack (model.comp (atOwner x) f) (atOwner a)) ↔
      (f.owner x).val.1 a = true := by
  constructor
  · exact fun h => h.1 ()
  · intro h
    have k := (consistent_iff A _).mp (f.owner x).property a h
    change (tickets A).report (f.owner x) (A.report a) = true at k
    rw [f.preserves] at k
    exact ⟨fun _ => h,fun _ => k⟩

def power (A : Site) : Power (C:=model) A where
  obj := tickets A
  member := test (gate A)
  quoteTest := by
    intro X p
    obtain ⟨m,h⟩ := all_masks (X:=pair X A) p
    exact ⟨issue m,fun x a => (decides _ x a).trans (h _)⟩
  ext := by
    intro X f g same
    change Site at X
    change Move X (tickets A) at f g
    have guest (x : X.guest.val) : f.guest x = g.guest x := by
      refine funext fun a => Bool.eq_iff_iff.mpr ?_
      exact (guest_observation f x a).symm.trans
        ((same (T:=guestOnly) (atGuest x) (atGuest a)).trans (guest_observation g x a))
    refine ext (fun x => Subtype.ext (Prod.ext ?_ ?_)) guest
    · refine funext fun a => Bool.eq_iff_iff.mpr ?_
      exact (owner_observation f x a).symm.trans
        ((same (T:=unit) (atOwner x) (atOwner a)).trans (owner_observation g x a))
    · exact (f.preserves x).trans ((guest _).trans (g.preserves x).symm)

theorem elementary : Elementary model :=
  necessity exact_sessions fun A => ⟨power A⟩

theorem available (A : Site) : Secure (issued (power A)) := deploy (power A)

end Catena.Universal.Views
