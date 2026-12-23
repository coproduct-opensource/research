import OneSaving
import RouteChecks
import EditFive

/-! The portable kernel fragment. Review once, then select a route
    subject to a list of pure vetoes and a live owner restriction.
    Applying two vetoes does not request two effects. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat}

def both (u v : Offer) : Offer := ⟨u.share && v.share,u.copy && v.copy⟩
def all : Offer := ⟨true,true⟩
def none : Offer := ⟨false,false⟩

def pick (o : Offer) : Route :=
  if o.share then .share else if o.copy then .copy else .refuse

def keep (g : List Offer) : Offer :=
  ⟨g.all Offer.share,g.all Offer.copy⟩

/-- The source checks each guard on the proposed route. -/
def decideEach (g : List Offer) (live : Offer) : Route :=
  if live.share && g.all (fun a => perform a .share) then .share
  else if live.copy && g.all (fun a => perform a .copy) then .copy
  else .refuse

theorem fuse (g : List Offer) (o : Offer) :
    decideEach g o = pick (both o (keep g)) := rfl

theorem attenuates (g : List Offer) (o : Offer) {q : Route} (k : q ≠ .refuse)
    (r : pick (both o (keep g)) = q) :
    perform o q = true ∧ ∀ j ∈ g, perform j q = true := by
  unfold pick at r
  split at r
  · rename_i m
    subst q
    have h := Bool.and_eq_true_iff.mp m
    exact ⟨h.1,List.all_eq_true.mp h.2⟩
  · split at r
    · rename_i m
      subst q
      have h := Bool.and_eq_true_iff.mp m
      exact ⟨h.1,List.all_eq_true.mp h.2⟩
    · exact (k r.symm).elim

theorem any_route (o : Offer) : perform o (pick o) = o.due := by
  rcases o with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem chain (g h : List Offer) : keep (g ++ h) = both (keep g) (keep h) := by
  simp only [keep,List.all_append,both]

theorem conjunction (o : Offer) (g : List Offer) :
    keep (o :: g) = both o (keep g) := rfl

theorem unit_l (o : Offer) : both all o = o := rfl

theorem unit_r (o : Offer) : both o all = o := by simp [all,both]

theorem exchange (o u : Offer) : both o u = both u o := by
  simp only [both,Bool.and_comm]

theorem regroup (o u v : Offer) : both (both o u) v = both o (both u v) := by
  simp only [both,Bool.and_assoc]

theorem replay_veto (o : Offer) : both o o = o := by simp [both]

theorem pick_support {o : Offer} (m : o.due = true) : pick o ≠ .refuse := by
  intro e
  have h := any_route o
  rw [e,m] at h
  contradiction

theorem offer_ext {u v : Offer} (a : u.share = v.share) (b : u.copy = v.copy) : u = v := by
  cases u; cases v; congr

theorem restrictions_detect (u v : Offer) :
    (∀ o, pick (both o u) = pick (both o v)) ↔ u = v := by
  constructor
  · intro f
    have share := f ⟨true,false⟩
    have copy := f ⟨false,true⟩
    apply offer_ext
    · change (if u.share then Route.share else .refuse) =
        (if v.share then .share else .refuse) at share
      cases x : u.share <;> cases y : v.share <;> first | rfl | rw [x,y] at share; contradiction
    · change (if u.copy then Route.copy else .refuse) =
        (if v.copy then .copy else .refuse) at copy
      cases x : u.copy <;> cases y : v.copy <;> first | rfl | rw [x,y] at copy; contradiction
  · rintro rfl _; rfl

theorem withdrawal_test :
    pick all = pick ⟨true,false⟩ ∧
    pick (both ⟨false,true⟩ all) ≠ pick (both ⟨false,true⟩ ⟨true,false⟩) :=
  ⟨rfl,by decide⟩

structure Term (n : Nat) where
  plan : Audit.Plan n
  guards : List Offer

structure Signature (n : Nat) where
  plan : Audit.Plan n
  rights : Offer

def normalize (t : Term n) : Signature n := ⟨t.plan,keep t.guards⟩

def Term.thenDo (t : Term n) (g : List Offer) := { t with guards := t.guards ++ g }
def Term.limit (t : Term n) (o : Offer) := { t with guards := o :: t.guards }
def Signature.restrict (s : Signature n) (o : Offer) := { s with rights := both o s.rights }

theorem compose (t : Term n) (g : List Offer) :
    normalize (t.thenDo g) = (normalize t).restrict (keep g) := by
  simp only [normalize,Term.thenDo,Signature.restrict,chain,exchange (keep g)]

theorem restrict (t : Term n) (o : Offer) :
    normalize (t.limit o) = (normalize t).restrict o := rfl

end Catena.Custody
