import ScopeStation

/-! Exact comparison checks every byte, including framing and the
    two prices. Authenticating the remote job, serial and event
    source is an external obligation. These equations alone prove
    conformance to an observation, not that it actually occurred. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

variable {serial : Nat} {bs : Bytes} {pt : Point}

def inspectSlip (serial : Nat) (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (pt : Point) (bs : Bytes) : Option (Slip n) :=
  if approve serial a c t j pt bs then decode n bs else Option.none

theorem decoded_iff (serial : Nat) (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (pt : Point) (bs : Bytes) (x : Slip n) :
    inspectSlip serial a c t j pt bs = some x ↔
    bs = encode x ∧ Fits n ∧ Admitted c t ∧ ∃ r, Realized a c t j r ∧
      mark r.moment = pt ∧ x = receiptOf serial t j r := by
  constructor
  · intro h
    unfold inspectSlip at h
    split at h
    · rename_i v
      obtain ⟨b,k,r,e,l,f⟩ := (exact_receipt _ _ _ _ _ _ _).mp v
      have q := (canonical_receipt _ _).mp h
      exact ⟨q,b,k,r,e,l,(encoded_injective _ _).mp (q.symm.trans f)⟩
    · contradiction
  · rintro ⟨rfl,b,h,r,e,rfl,rfl⟩
    rw [inspectSlip,ite_eq_left ((exact_receipt _ _ _ _ _ _ _).mpr ⟨b,h,r,e,rfl,rfl⟩),round_trip]

theorem returned_receipt (b : Fits n) (h : Admitted c t) (a : Audit.Batch n)
    (serial : Nat) (j : Job n) (s : Arm.Core) (k : When)
    (e : drive a c t j (canonicalDevice t s) k = some r) :
    inspectSlip serial a c t j (mark r.moment) (encode (receiptOf serial t j r)) =
    some (receiptOf serial t j r) :=
  (decoded_iff _ _ _ _ _ _ _ _).mpr ⟨rfl,b,h,r,⟨_,k,e⟩,rfl,rfl⟩

theorem no_substitution {hs : Bytes}
    (v : approve serial a c t j pt bs = true) (h : hs ≠ bs) :
    inspectSlip serial a c t j pt hs = Option.none := by
  have same {b : Bytes} (u : approve serial a c t j pt b = true) :
      b = forecast serial a c t j pt := of_decide_eq_true (Bool.and_eq_true_iff.mp u).2
  exact ite_eq_right fun e => h ((same e).trans (same v).symm)

theorem detects_fields (x y : Slip n)
    (v : approve serial a c t j pt (encode x) = true)
    (e : y.binding ≠ x.binding ∨ y.moment ≠ x.moment ∨ y.state ≠ x.state ∨
         y.charge ≠ x.charge ∨ y.debit ≠ x.debit ∨ y.stamp ≠ x.stamp) :
    inspectSlip serial a c t j pt (encode y) = Option.none := by
  apply no_substitution v
  intro w
  obtain rfl := (encoded_injective _ _).mp w
  simp at e

theorem cannot_move {i : Point} {s : Nat}
    (u : approve serial a c t j pt bs = true) (v : approve s a c t j i bs = true) :
    serial = s ∧ pt = i := by
  obtain ⟨_,_,_,_,rfl,d⟩ := (exact_receipt _ _ _ _ _ _ _).mp u
  obtain ⟨_,_,_,_,rfl,e⟩ := (exact_receipt _ _ _ _ _ _ _).mp v
  have x := (encoded_injective _ _).mp (d.symm.trans e)
  exact ⟨congrArg (fun w => w.binding.serial) x,congrArg (fun w => mark w.moment) x⟩

end Catena.Custody
