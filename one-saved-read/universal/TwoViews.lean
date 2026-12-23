import TransportPowers
import Catalogues

/-! Finite private and public views. A report can exist without
    a private preimage. An observer sees only the restriction of the
    owner's output. No reverse operation is supplied. -/
set_option backward.match.sparseCases false
namespace Catena.Universal.Views

open Finite

structure Site where
  owner : Catalogue
  guest : Catalogue
  report : owner.val → guest.val

structure Move (A B : Site) where
  owner : A.owner.val → B.owner.val
  guest : A.guest.val → B.guest.val
  preserves : ∀ x, B.report (owner x) = guest (A.report x)

variable {A B D X Y Z T : Site}

theorem ext {f g : Move A B} (h : ∀ x, f.owner x = g.owner x)
    (k : ∀ y, f.guest y = g.guest y) : f = g := by
  cases f
  cases g
  congr
  · exact funext h
  · exact funext k

def unit : Site := ⟨done,done,id⟩
def guestOnly : Site := ⟨slots 0,done,Fin.elim0⟩
def secret : Site := ⟨bit,done,fun _ => ()⟩

def pair (A B : Site) : Site :=
  ⟨both A.owner B.owner,both A.guest B.guest,fun x => (A.report x.1,B.report x.2)⟩

def model : Frame where
  Obj := Site
  Term := Move
  ident _ := ⟨id,id,fun _ => rfl⟩
  comp f g := ⟨fun x => g.owner (f.owner x),fun y => g.guest (f.guest y),
    fun x => (g.preserves _).trans (congrArg g.guest (f.preserves x))⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  empty := unit
  forget _ := ⟨fun _ => (),fun _ => (),fun _ => rfl⟩
  trivial _ := ext (fun _ => rfl) (fun _ => rfl)
  joint := pair
  first _ _ := ⟨Prod.fst,Prod.fst,fun _ => rfl⟩
  second _ _ := ⟨Prod.snd,Prod.snd,fun _ => rfl⟩
  pack f g := ⟨fun x => (f.owner x,g.owner x),fun y => (f.guest y,g.guest y),
    fun x => Prod.ext (f.preserves x) (g.preserves x)⟩
  take₁ _ _ := rfl
  take₂ _ _ := rfl
  rebuild _ := rfl

def atOwner (x : X.owner.val) : Move unit X :=
  ⟨fun _ => x,fun _ => X.report x,fun _ => rfl⟩

def atGuest (y : X.guest.val) : Move guestOnly X :=
  ⟨Fin.elim0,fun _ => y,fun i => Fin.elim0 i⟩

theorem private_mono (m : Move A B) (h : Monic (C:=model) m) :
    Function.Injective m.owner := by
  intro x y eq
  have e := h (X:=unit) (atOwner x) (atOwner y)
    (ext (fun _ => eq) (fun _ => (m.preserves x).symm.trans
      ((congrArg B.report eq).trans (m.preserves y))))
  exact congrArg (fun v : Move unit A => v.owner ()) e

theorem public_mono (m : Move A B) (h : Monic (C:=model) m) :
    Function.Injective m.guest := by
  intro x y eq
  have e := h (X:=guestOnly) (atGuest x) (atGuest y)
    (ext (fun i => Fin.elim0 i) (fun _ => eq))
  exact congrArg (fun v : Move guestOnly A => v.guest ()) e

theorem monic_iff (m : Move A B) : Monic (C:=model) m ↔
    Function.Injective m.owner ∧ Function.Injective m.guest := by
  refine ⟨fun h => ⟨private_mono m h,public_mono m h⟩,?_⟩
  rintro ⟨a,b⟩ T x y eq
  exact ext (fun i => a (congrArg (fun u : Move T B => u.owner i) eq))
    (fun i => b (congrArg (fun u : Move T B => u.guest i) eq))

theorem confinement (f : Move A B) {x y : A.owner.val} (same : A.report x = A.report y) :
    B.report (f.owner x) = B.report (f.owner y) :=
  (f.preserves x).trans ((congrArg f.guest same).trans (f.preserves y).symm)

theorem hidden_bit (b : Bool) : secret.report b = secret.report (!b) ∧ b ≠ !b :=
  ⟨rfl,by cases b <;> decide⟩

end Catena.Universal.Views
