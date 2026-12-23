import ScopeFormat

/-! A protected receipt. Its serial names a separately supplied
    job, terms and issuance context. Include both programs and all
    fifteen block words before and after the observed prefix. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

structure Binding where
  serial : Nat
  plan : Bytes
  image : Bytes
  who : Request
  before : List Word

structure Slip (n : Nat) where
  binding : Binding
  moment : Moment n
  state : List Word
  charge : Audit.Bill
  debit : Nat
  stamp : Option Stamp

def bindingFields : Codec Binding :=
  convert (Tape.pair variableNat (Tape.pair (chunk octet) (Tape.pair (chunk octet)
    (Tape.pair requestFields (chunk le32)))))
    (fun b => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2⟩)
    (fun x => (x.serial,x.plan,x.image,x.who,x.before))
    fun _ => rfl

def slipFields (n : Nat) : Codec (Slip n) :=
  convert (Tape.pair bindingFields (Tape.pair (progress n) (Tape.pair (chunk le32)
    (Tape.pair denomination (Tape.pair variableNat (optional (Tape.pair requestFields way)))))))
    (fun b => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2⟩)
    (fun x => (x.binding,x.moment,x.state,x.charge,x.debit,x.stamp))
    fun _ => rfl

def snapshot15 (m : Memory) := (List.range 15).map m

def receiptOf (serial : Nat) (t : Term n) (j : Job n) (r : Entry n) : Slip n :=
  ⟨⟨serial,emit (normalize t),Arm.image,j.req,snapshot15 j.mem⟩,
    r.moment,snapshot15 r.post,r.charge,r.debit,r.stamp⟩

def encode (x : Slip n) : Bytes := 67 :: 82 :: 1 :: (slipFields n).push x []

def decode (n : Nat) : Bytes → Option (Slip n)
  | 67 :: 82 :: 1 :: bs =>
    match (slipFields n).read bs with
    | some (v,[]) => if (slipFields n).push v [] = bs then some v else Option.none
    | _ => Option.none
  | _ => Option.none

theorem round_trip (x : Slip n) : decode n (encode x) = some x := by
  rw [encode,decode,Codec.round]
  exact ite_eq_left rfl

theorem canonical_receipt (x : Slip n) (bs : Bytes) :
    decode n bs = some x ↔ bs = encode x := by
  refine ⟨?_,fun e => e.symm ▸ round_trip _⟩
  intro h
  rw [decode.eq_def] at h
  split at h
  · split at h
    · split at h
      · rename_i eq
        cases h
        rw [encode,eq]
      · contradiction
    · contradiction
  · contradiction

theorem encoded_injective (x y : Slip n) : encode x = encode y ↔ x = y := by
  constructor
  · intro e
    exact Option.some.inj ((round_trip x).symm.trans ((congrArg (decode n) e).trans (round_trip y)))
  · exact congrArg _

theorem faithful_receipt (serial : Nat) (t : Term n) (j : Job n) (r z : Entry n)
    (u : Respect j r) (v : Respect j z) :
    encode (receiptOf serial t j r) = encode (receiptOf serial t j z) ↔ r = z := by
  rw [encoded_injective]
  refine ⟨fun e => ?_,fun y => by rw [y]⟩
  have cells : snapshot15 r.post = snapshot15 z.post := congrArg Slip.state e
  have post : r.post = z.post := by
    funext i
    cases Nat.lt_or_ge i 15 with
    | inl k => exact List.map_inj_left.mp cells _ (List.mem_range.mpr k)
    | inr k => exact (u.1 i (.inr k)).trans (v.1 i (.inr k)).symm
  have moment : r.moment = z.moment := congrArg Slip.moment e
  have pay : r.charge = z.charge := congrArg Slip.charge e
  have debit : r.debit = z.debit := congrArg Slip.debit e
  have stamp : r.stamp = z.stamp := congrArg Slip.stamp e
  cases r;cases z;congr

end Catena.Custody
