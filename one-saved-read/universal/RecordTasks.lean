import ViewCodes

/-! Two local readouts and exact records. The tasks quantify over
    finite tables. Only pure computations may be copied. -/
namespace Catena.Universal.Views.Formats

open Finite

def visible (C : Catalogue) : Site := ⟨C,C,id⟩

/-- Fix the possible record formats. A program is a pair of finite
    tables satisfying the report law. There is no promise of a
    decoder for arbitrary policy objects or a confidential bit. -/
structure Kit where
  has : Site → Prop
  blank : has unit
  join : ∀ {A B}, has A → has B → has (pair A B)

variable {A B D X Y H : Site} (K : Kit)

/-- Matching a pair of results must retain exactly one record per
    matching input at each view. No choice of a private preimage is
    required for a public record. -/
structure Log (f g : Move A B) (m : Move D A) : Prop where
  privateKey : Function.Injective m.owner
  publicKey : Function.Injective m.guest
  owners : ∀ x, (∃ i, m.owner i = x) ↔ f.owner x = g.owner x
  guests : ∀ y, (∃ i, m.guest i = y) ↔ f.guest y = g.guest y

def Reconcile := ∀ {A B}, K.has A → K.has B → ∀ f g : Move A B,
  ∃ D, K.has D ∧ ∃ m : Move D A, Log f g m

/-- An accepted private pair with identical public output. -/
def Private := ∃ H, K.has H ∧ ∃ a b, a ≠ b ∧ H.report a = H.report b

/-- Only the observable formats count. Physical representations can vary. -/
def Stores (X : Site) := ∃ A, K.has A ∧ Nonempty (Iso (C:=model) A X)
def Complete := ∀ X, Stores K X

def all : Kit := ⟨fun _ => True,trivial,fun _ _ => trivial⟩

abbrev Local := { X // K.has X }

def frame : Frame where
  Obj := Local K
  Term A B := Move A.val B.val
  ident A := model.ident A.val
  comp f g := model.comp f g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  empty := ⟨unit,K.blank⟩
  forget A := model.forget A.val
  trivial _ := Views.ext (fun _ => rfl) (fun _ => rfl)
  joint A B := ⟨pair A.val B.val, K.join A.property B.property⟩
  first A B := model.first A.val B.val
  second A B := model.second A.val B.val
  pack f g := model.pack f g
  take₁ _ _ := rfl
  take₂ _ _ := rfl
  rebuild _ := rfl

/-- Fixed observations determine the semantics by a fully faithful,
    essentially surjective comparison. -/
def meaning (h : Complete K) : Comparison.Interpretation (frame K) model where
  obj X := X.val
  map f := f
  identity _ := rfl
  composition _ _ := rfl
  faithful _ _ e := e
  full k := ⟨k,rfl⟩
  represents := by
    intro X
    obtain ⟨A,a,i⟩ := h X
    exact ⟨⟨A,a⟩,i⟩

theorem rich (h : Complete K) : Elementary (frame K) :=
  Comparison.elementary (meaning K h) Views.elementary

end Catena.Universal.Views.Formats
