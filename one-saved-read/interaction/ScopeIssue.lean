import ScopeRun

/-! The issuer can validate a proposed program without enumerating all
    alternatives. A handle is not a verdict. The inspector compares
    against terms supplied independently of the proposed artifact. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {c : Audit.Terms n} {t : Term n}

attribute [local instance] Audit.allowedDec

def check (c : Audit.Terms n) (t : Term n) (bs : List UInt8) :=
  decide (n < 256) && decide (bs = emit (normalize t)) && decide (Audit.Allowed c t.plan)

theorem admitted (c : Audit.Terms n) (t : Term n) :
    Audit.Allowed c t.plan ↔ Admitted c t := by
  unfold Admitted
  rw [Audit.candidates,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨Audit.searched h.1,h⟩,And.right⟩

theorem checks (c : Audit.Terms n) (t : Term n) (bs : List UInt8) :
    check c t bs = true ↔ Fits n ∧ bs = emit (normalize t) ∧ Admitted c t := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,Fits,and_assoc,admitted]

def checkedRun (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (w : Audit.Input n)
    (o : Offer) (bs : List UInt8) : Option (Trace n) :=
  if check c t bs then
    interpret c.price (Audit.handle t.plan w.1) (Audit.cell a w) o bs
  else Option.none

theorem admitted_call (a : Audit.Batch n) (w : Audit.Input n) (o : Offer)
    (bs : List UInt8) (x : Trace n) :
    checkedRun a c t w o bs = some x ↔
    (Fits n ∧ bs = emit (normalize t) ∧ Admitted c t) ∧ x = source a c t w o := by
  unfold checkedRun
  split
  · rename_i e
    have q := (checks _ _ _).mp e
    rw [q.2.1,compiled a q.2.2 q.1]
    exact ⟨fun k => ⟨⟨q.1,rfl,q.2.2⟩,(Option.some.inj k).symm⟩,
      fun k => congrArg some k.2.symm⟩
  · rename_i e
    exact ⟨(fun k => nomatch k),fun k => (e ((checks _ _ _).mpr k.1)).elim⟩

theorem changed (a : Audit.Batch n) (w : Audit.Input n) (o : Offer)
    {bs : List UInt8} (e : bs ≠ emit (normalize t)) :
    checkedRun a c t w o bs = Option.none := by
  exact ite_eq_right (fun h => e ((checks _ _ _).mp h).2.1)

theorem revoke_read (a : Audit.Batch 2) (g : List Offer) (w : Audit.Input 2) (o : Offer)
    (bs : List UInt8) :
    checkedRun a Audit.withheld ⟨Audit.aFirst,g⟩ w o bs = Option.none := by
  apply ite_eq_right
  intro e
  have k := ((checks _ _ _).mp e).2.2
  have q := Audit.Geometry.erase a k 0
  have f : Audit.Geometry.machine a Audit.withheld Audit.aFirst 0 =
      Audit.code (Audit.aFirst 0) := q
  rw [(Audit.Geometry.stops a).1] at f
  contradiction

end Catena.Custody
