import ScopeThreshold

/-! From a legal audit order to the unique program, all permitted
    native stops, and the exact observations accepted by an offline
    checker. The implementation and the tests use separate semantics. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

open Universal Universal.Views
open Audit.Geometry

universe u v w
variable {C : Frame.{u,v}} {K : Formats.Kit} {m : Nat} {seed : Audit.Batch m}

structure Realization (P : Formats.Presenter C K)
    (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (h : Admitted c t) (bs : Bytes) : Prop where
  generated : Derived P a c t bs
  unique : ∀ p, Derived P a c t p → p = bs
  canonicalCode : ∀ t' (k : Admitted c t'),
    (Equal a c t t' ↔ Calls.Isomorphic (normal h) (normal k)) ∧
    (Calls.Isomorphic (normal h) (normal k) ↔ bs = emit (normalize t'))
  driver : ∀ (j : Job n) (s : Arm.Core) (k : When),
    ∃ r, drive a c t j ⟨bs,Arm.image,s,Option.none⟩ k = some r ∧
      Path a c t j r ∧
      ∀ serial, inspectSlip serial a c t j (mark r.moment) (encode (receiptOf serial t j r)) =
        some (receiptOf serial t j r)
  comparison : ∀ {X : Type w} (E : Experiment n X) (S : Support n),
    ExactSupport E S → Corresponds a c t (normalize t) (admitted_form h) E S
  stops : ∀ {X : Type w} (E : Experiment n X) (S : Support n),
    ExactSupport E S → ∀ s, Checked c (normalize t) (admitted_form h) S ↔
      ∀ x, ∃ k, drive a c t (E.job x) ⟨bs,Arm.image,s,Option.none⟩ k = some (E.out x)
  complete : ∀ serial j pt wire (x : Slip n),
    inspectSlip serial a c t j pt wire = some x ↔
      wire = encode x ∧ ∃ r, Realized a c t j r ∧ mark r.moment = pt ∧
        x = receiptOf serial t j r

theorem implements (P : Formats.Presenter C K) (g : Pilot K seed)
    (a : Audit.Batch n) (b : Fits n) (i : Fin n) (h : Admitted c t) :
    Realization.{u,v,w} P a c t h (emit (normalize t)) := by
  refine ⟨derived P g a h,fun _ => output_unique P a h,fun _ k => canonical a i b h k,
    ?_,fun _ _ e => five a h e,fun _ _ e s => exact_implementation a h b s e,?_⟩
  · intro j s k
    obtain ⟨r,e,p⟩ := invoked h a j (canonicalDevice t s) b installed_image rfl k
    exact ⟨r,e,p,fun serial => returned_receipt b h a serial j s k e⟩
  · intro serial j pt wire x
    refine (decoded_iff _ _ _ _ _ _ _ _).trans ?_
    exact and_congr Iff.rfl ⟨fun k => k.2.2,fun k => ⟨b,h,k⟩⟩

theorem compile_all (P : Formats.Presenter C K) (g : Pilot K seed)
    (a : Audit.Batch n) (b : Fits n) (i : Fin n) (c : Audit.Terms n)
    (d : Audit.Desk n) (ok : Audit.Meets a c d) (ls : List Offer) :
    ∃ t : Term n, ∃ h : Admitted c t, t.guards = ls ∧ Audit.Refines t.plan d ∧
      Audit.AtMost c.price (Audit.compile t.plan) d ∧ Audit.Optimal a c (Audit.compile t.plan) ∧
      ∃ bs, Realization.{u,v,w} P a c t h bs := by
  obtain ⟨p,k,f,e⟩ := Audit.complete ok
  exact ⟨⟨p,ls⟩,k,rfl,f,e,Audit.optimal a k,_,implements (c:=c) (t:=⟨p,ls⟩) P g a b i k⟩

end Catena.Custody
