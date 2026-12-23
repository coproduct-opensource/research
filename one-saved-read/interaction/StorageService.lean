import Catalogues

/-! A dispatcher is asked for one decision. The custodian may execute a shared edit or make a separate private copy only with the corresponding permission. The scheduler may depend on actual success. Its future choices here do not depend on which of the two successful routes was taken. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage

open Universal Universal.Finite
variable {X B C : Catalogue}

inductive Route where
  | refuse
  | share
  | copy
  deriving DecidableEq, Repr

inductive Duty where
  | exact
  | guarded
  deriving DecidableEq, Repr

structure Offer where
  share : Bool
  copy : Bool
  deriving DecidableEq, Repr

def Offer.due (o : Offer) := o.share || o.copy

/-- Service-side decision, even for a proposal from outside the compiled system. -/
def perform (o : Offer) : Route → Bool
  | .refuse => false
  | .share => o.share
  | .copy => o.copy

def Accepts (a : Duty) (o : Offer) (r : Route) :=
  perform o r = o.due ∧ (a = .exact → o.due = false → r = .refuse)

def permits (a : Duty) (o : Offer) (r : Route) :=
  decide (perform o r = o.due) &&
    (decide (a = Duty.guarded) || o.due || decide (r = Route.refuse))

theorem permits_iff {a : Duty} {o : Offer} {r : Route} :
    permits a o r = true ↔ Accepts a o r := by
  cases a <;> cases o with
  | mk x y => cases x <;> cases y <;> cases r <;> simp [permits,Accepts,perform,Offer.due]

end Catena.Interaction.Storage
