import Relay

/-! Select obligations on the same peer before asking whether a
    realization exists. Removing an obligation does not fix an encoding
    or change the allowed program contexts. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Laws

inductive Save where
  | coverage | agreement | restoration | reachable | privacy
  deriving DecidableEq

inductive Grant where
  | provision | sound | complete | privacy
  deriving DecidableEq

inductive Clause where
  | relay (law : Save)
  | policy (law : Grant)
  deriving DecidableEq

variable {C : Frame.{u,v}} {A B D : C.Obj} {f : A ⟶ D} {g : B ⟶ D}

def stores (r : Relay f g) : Save → Prop
  | .coverage => ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B),
      a ≫ f = b ≫ g → ∃ t, r.stores a b t
  | .agreement => ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B) (t : X ⟶ r.saved),
      r.stores a b t → a ≫ f = b ≫ g
  | .restoration => ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B) (t : X ⟶ r.saved),
      r.stores a b t → t ≫ r.resumeLeft = a ∧ t ≫ r.resumeRight = b
  | .reachable => ∀ {X : C.Obj} (t : X ⟶ r.saved), ∃ a b, r.stores a b t
  | .privacy => ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B) (s t : X ⟶ r.saved),
      r.stores a b s → r.stores a b t →
      ∀ {Z : C.Obj} (observe : r.saved ⟶ Z), s ≫ observe = t ≫ observe

def grants (s : Channel A) : Grant → Prop
  | .provision => Available s
  | .sound => Sound s
  | .complete => Complete s
  | .privacy => Private s

theorem relay_laws (r : Relay f g) : (∀ k, stores r k) ↔ Interoperates r := by
  constructor
  · intro p
    exact ⟨p .coverage,p .agreement,p .restoration,p .reachable,p .privacy⟩
  · intro p k
    cases k with
    | coverage => exact p.join
    | agreement => exact p.valid
    | restoration => exact p.faithful
    | reachable => exact p.reachable
    | privacy => exact p.privateResume

theorem grant_laws (s : Channel A) : (∀ k, grants s k) ↔ Secure s := by
  constructor
  · intro p
    exact ⟨p .provision,p .sound,p .complete,p .privacy⟩
  · intro p k
    cases k with
    | provision => exact p.available
    | sound => exact p.sound
    | complete => exact p.complete
    | privacy => exact p.privateDelivery

def SavesExcept (C : Frame) (except : Save) :=
  ∀ {A B D : C.Obj} (f : A ⟶ D) (g : B ⟶ D),
    ∃ r : Relay f g, ∀ k, k ≠ except → stores r k

def GrantsExcept (C : Frame) (except : Grant) :=
  ∀ A : C.Obj, ∃ s : Channel A, ∀ k, k ≠ except → grants s k

/-- The scope of the existential matters. One implementation must
    simultaneously meet the selected obligations at its interface. -/
structure Offers (C : Frame) (mask : Clause → Bool) : Prop where
  relay : ∀ {A B D : C.Obj} (f : A ⟶ D) (g : B ⟶ D),
    ∃ r : Relay f g, ∀ k, mask (.relay k) = true → stores r k
  policy : ∀ A : C.Obj,
    ∃ s : Channel A, ∀ k, mask (.policy k) = true → grants s k

def omitOne (c k : Clause) := decide (k ≠ c)

theorem sufficient {mask : Clause → Bool} (all : ∀ k, mask k = true)
    (has : Offers C mask) : Elementary C := by
  apply fundamental.mp
  constructor
  · intro A B D f g
    obtain ⟨r,h⟩ := has.relay f g
    exact ⟨r,(relay_laws r).mp (fun k => h k (all _))⟩
  · intro A
    obtain ⟨s,h⟩ := has.policy A
    exact ⟨s,(grant_laws s).mp (fun k => h k (all _))⟩

theorem implements (elementary : Elementary C) (mask : Clause → Bool) : Offers C mask := by
  obtain ⟨j,p⟩ := fundamental.mpr elementary
  constructor
  · intro A B D f g
    obtain ⟨r,h⟩ := j f g
    exact ⟨r,fun k _ => (relay_laws r).mpr h k⟩
  · intro A
    obtain ⟨s,h⟩ := p A
    exact ⟨s,fun k _ => (grant_laws s).mpr h k⟩

end Catena.Universal.Laws
