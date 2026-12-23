import TwoViews
import FiniteJoins

/-! Exact sessions are computed separately in each authorized
    view. Restriction sends an actual match to a public match. -/
set_option backward.match.sparseCases false
namespace Catena.Universal.Views

open Finite
variable {A B D X Y Z T : Site}


variable (f : Move A D) (g : Move B D)

def sessions : Site where
  owner := (Finite.join (A:=A.owner) (B:=B.owner) (D:=D.owner) f.owner g.owner).meet
  guest := (Finite.join (A:=A.guest) (B:=B.guest) (D:=D.guest) f.guest g.guest).meet
  report p := ⟨(A.report p.val.1,B.report p.val.2),decide_eq_true (by
    have w : f.owner p.val.1 = g.owner p.val.2 := of_decide_eq_true p.property
    exact (f.preserves _).symm.trans ((congrArg D.report w).trans (g.preserves _)))⟩

def left : Move (sessions f g) A :=
  ⟨fun p => p.val.1,fun p => p.val.1,fun _ => rfl⟩

def right : Move (sessions f g) B :=
  ⟨fun p => p.val.2,fun p => p.val.2,fun _ => rfl⟩

def glue : Glue (C:=model) f g where
  meet := sessions f g
  l := left f g
  r := right f g
  agrees := ext (fun p => of_decide_eq_true p.property) (fun p => of_decide_eq_true p.property)
  cover := by
    intro T a b eq
    change Site at T
    change Move T A at a
    change Move T B at b
    let p : Move T (sessions f g) := {
      owner i := ⟨(a.owner i,b.owner i),decide_eq_true
        (congrArg (fun v : Move T D => v.owner i) eq)⟩
      guest i := ⟨(a.guest i,b.guest i),decide_eq_true
        (congrArg (fun v : Move T D => v.guest i) eq)⟩
      preserves i := Subtype.ext (Prod.ext (a.preserves i) (b.preserves i)) }
    exact ⟨p,rfl,rfl⟩
  unique := by
    intro T u v l r
    exact ext (fun i => Subtype.ext (Prod.ext
      (congrArg (fun a : Move T A => a.owner i) l)
      (congrArg (fun b : Move T B => b.owner i) r)))
      (fun i => Subtype.ext (Prod.ext
      (congrArg (fun a : Move T A => a.guest i) l)
      (congrArg (fun b : Move T B => b.guest i) r)))

theorem exact_sessions : AllMatches model := fun f g => ⟨glue f g⟩

def choose (b : Bool) : Move unit secret := atOwner b

def conflict := sessions (choose false) (choose true)

theorem no_private_match (x : conflict.owner.val) : False :=
  Bool.noConfusion (show false = true from of_decide_eq_true x.property)

def public_match : conflict.guest.val := ⟨((),()),rfl⟩

theorem unreachable : ¬ ∃ x, conflict.report x = public_match :=
  fun ⟨x,_⟩ => no_private_match x

end Catena.Universal.Views
