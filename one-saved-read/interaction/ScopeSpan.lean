import ScopeObserve
import ReplyIsomorphism

/-! The normalized interaction is a partial span of two-view tables.
    The issuer supplies the handle for the actual row, even on failure.
    Only the ordered schedule is public. The realized tape, verdict
    and residual grants remain in custody. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

open Universal Universal.Views

variable {n : Nat} {s t : Term n} {c : Audit.Terms n}

theorem admitted_form (h : Admitted c t) : Audit.Form t.plan :=
  ((Audit.Geometry.decision _ _).mp h).1

def sequences (n : Nat) : Finite.Catalogue :=
  ⟨{xs // xs ∈ Audit.words n n},(Audit.words n n).attach,List.mem_attach _,inferInstance⟩

def request (n : Nat) : Site :=
  ⟨Finite.both (Finite.both (Finite.slots n) Finite.bit) (Finite.slots n),
    Finite.slots n,Prod.snd⟩

def response (n : Nat) : Site :=
  ⟨Finite.both (sequences n) (Finite.both (sequences n)
    (Finite.both Finite.bit (Finite.both Finite.bit Finite.bit))),
    sequences n,Prod.fst⟩

def bindRow (p : Audit.Plan n) : Move (Audit.Geometry.file p) (request n) :=
  ⟨fun w => (w,Audit.handle p w.1),id,fun _ => rfl⟩

theorem bound_injective (p : Audit.Plan n) : Monic (C:=model) (bindRow p) :=
  (monic_iff _).mpr ⟨fun _ _ e => congrArg Prod.fst e,fun _ _ e => e⟩

def encodeRight (o : Offer) := (o.share,o.copy)
def decodeRight (b : Bool × Bool) : Offer := ⟨b.1,b.2⟩

def admitIf (b : Bool) (o : Offer) := if b then o else none

def schedules (p : Audit.Plan n) (h : Audit.Form p) (z : Fin n) :
    (sequences n).val := ⟨p z,Audit.enough (h.once z)⟩

def billable (p : Audit.Plan n) (h : Audit.Form p) (w : Audit.Input n) :
    (sequences n).val :=
  ⟨Audit.tape p w,Audit.enough ((h.once _).sublist (Audit.tape_inside p w))⟩

def meaning (u : Signature n) (h : Audit.Form u.plan) :
    Move (Audit.Geometry.file u.plan) (response n) where
  owner w := (schedules u.plan h (Audit.handle u.plan w.1),
    billable u.plan h w,w.2,encodeRight (admitIf w.2 u.rights))
  guest z := schedules u.plan h z
  preserves _ := rfl

abbrev InteractionSpan (n : Nat) :=
  Calls.Part (C:=model) (request n) (response n)

def span (u : Signature n) (h : Audit.Form u.plan) : InteractionSpan n :=
  ⟨Audit.Geometry.file u.plan,bindRow _,meaning u h,bound_injective _⟩

def normal (h : Admitted c t) := span (normalize t) (admitted_form h)

theorem faithful (u v : Signature n) (h : Audit.Form u.plan) (k : Audit.Form v.plan)
    (i : Fin n) :
    Calls.Isomorphic (span u h) (span v k) ↔ u = v := by
  constructor
  · rintro ⟨j,l,r⟩
    let f : Move (Audit.Geometry.file u.plan) (Audit.Geometry.file v.plan) := j.to
    have input : model.comp f (bindRow v.plan) = bindRow u.plan := l
    have output : model.comp f (meaning v k) = meaning u h := r
    have p (z : Fin n) : f.guest z = z :=
      congrArg (fun a : Move (Audit.Geometry.file u.plan) (request n) => a.guest z) input
    have q (w : Audit.Input n) : f.owner w = w :=
      congrArg (fun a : Move (Audit.Geometry.file u.plan) (request n) => (a.owner w).1) input
    apply injective_signature
    · apply funext
      intro z
      have e : v.plan (f.guest z) = u.plan z :=
        congrArg (fun a : Move (Audit.Geometry.file u.plan) (response n) => (a.guest z).val) output
      rw [p] at e
      exact e.symm
    · have e : admitIf (f.owner (i,true)).2 v.rights = u.rights :=
        congrArg (fun a : Move (Audit.Geometry.file u.plan) (response n) =>
          decodeRight (a.owner (i,true)).2.2.2) output
      erw [q (i,true)] at e
      exact e.symm
  · rintro rfl
    exact Calls.isomorphic_iff.mpr rfl

theorem full_abstraction (a : Audit.Batch n) (i : Fin n)
    (h : Admitted c s) (k : Admitted c t) :
    Equal a c s t ↔ Calls.Isomorphic (normal h) (normal k) :=
  (observations a i h k).trans (faithful _ _ _ _ i).symm

end Catena.Custody
