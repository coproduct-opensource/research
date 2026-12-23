import ScopeLimits

/-! The owner, the independent route specification, all vetoes and the
    batch audit must agree at use. Gate implementations supply no part
    of the operational definition of permission. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

open Federation

variable {n : Nat} {c : Audit.Terms n} {t : Term n}

/-- The action row need not be one of the paid calibration rows.
    The exactness theorem is what permits this separation. -/
structure Job (n : Nat) where
  input : Audit.Input n
  action : Row
  falls : Falling action
  limit : Offer
  mem : Memory
  req : Request

def rightAt (r : Row) : Offer := ⟨requested r .share,requested r .copy⟩

def fromGates (s : Settings) (r : Row) : Offer := ⟨effective s r .share,effective s r .copy⟩

def contacts (j : Job n) :=
  both (fromGates (Audit.service j.input) j.action) j.limit

def liveAt (j : Job n) := both (offer j.mem j.req) (contacts j)

/-- No choice of route is built into the service specification. -/
def Mandate (a : Audit.Batch n) (t : Term n) (j : Job n) (q : Route) :=
  Permitted j.mem j.req q ∧ Audit.Good a j.input ∧
    perform (rightAt j.action) q = true ∧ perform j.limit q = true ∧
    ∀ o ∈ t.guards, perform o q = true

def budget (u : Signature n) (j : Job n) (ok : Bool) :=
  both (contacts j) (admitIf ok u.rights)

def rightsOf (u : Signature n) (j : Job n) :=
  both (offer j.mem j.req) (budget u j j.input.2)

theorem reports (a : Audit.Batch n) (j : Job n) (h : j.input.2 = true) :
    fromGates (Audit.service j.input) j.action = rightAt j.action := by
  have k := (Audit.certified a j.input).mp ((Audit.good_iff a _).mpr h)
  exact offer_ext (action_law k j.falls .share) (action_law k j.falls .copy)

theorem parts (o v : Offer) (q : Route) :
    perform (both o v) q = true ↔ perform o q = true ∧ perform v q = true := by
  cases q <;> simp [perform,both]

theorem guards_allow (g : List Offer) {q : Route} (k : q ≠ .refuse) :
    perform (keep g) q = true ↔ ∀ o ∈ g, perform o q = true := by
  cases q with
  | refuse => contradiction
  | share => exact List.all_eq_true
  | copy => exact List.all_eq_true

theorem on_success (b : Bool) (o : Offer) (q : Route) :
    perform (admitIf b o) q = true ↔ b = true ∧ perform o q = true := by
  cases b <;> cases q <;> simp [perform,admitIf,none]

theorem justified (a : Audit.Batch n) (t : Term n) (j : Job n) (q : Route) :
    perform (rightsOf (normalize t) j) q = true ↔ Mandate a t j q := by
  rw [rightsOf,budget,parts,offer_iff,parts,on_success,contacts,parts,Mandate,Audit.good_iff]
  constructor
  · rintro ⟨p,⟨h,k⟩,l,r⟩
    rw [reports a j l] at h
    exact ⟨p,l,h,k,(guards_allow _ p.1).mp r⟩
  · rintro ⟨p,l,h,k,r⟩
    rw [reports a j l]
    exact ⟨p,⟨h,k⟩,l,(guards_allow _ p.1).mpr r⟩

def choose (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n) :=
  source a c t j.input (liveAt j)

theorem dispatches (a : Audit.Batch n) (h : Admitted c t) (j : Job n) :
    (choose a c t j).route = pick (rightsOf (normalize t) j) := by
  unfold choose
  rw [erased a h]
  change (if j.input.2 then pick (both (liveAt j) (normalize t).rights) else .refuse) = _
  rw [rightsOf,budget,← regroup,liveAt]
  cases j.input.2 <;> simp [admitIf,both,pick,none]

end Catena.Custody
