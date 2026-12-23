import ScopeMandate

/-! An exclusive loan of the block can remove either of the two
    permission words before the leaf runs. It cannot create a right
    or change the name, payload, debit or receipt. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {m : Memory} {p : Request} {q : Route}

def mask (m : Memory) (o : Offer) : Memory
  | 4 => if o.share then m 4 else 0
  | 5 => if o.copy then m 5 else 0
  | i => m i

theorem untouched_by_mask (m : Memory) (o : Offer) (i : Nat)
    (four : i ≠ 4) (five : i ≠ 5) : mask m o i = m i := by
  unfold mask
  split <;> first | rfl | contradiction

theorem live_rights (m : Memory) (p : Request) (o : Offer) :
    offer (mask m o) p = both (offer m p) o := by
  have e : current (mask m o) p = current m p := rfl
  cases o with
  | mk s b =>
    cases s <;> cases b <;>
      apply offer_ext <;> simp [offer,e,both,shareRight,copyRight,mask] <;> rfl

theorem permitted_mask (o : Offer) :
    Permitted (mask m o) p q ↔ Permitted m p q ∧ perform o q = true := by
  rw [← offer_iff,live_rights,parts,offer_iff]

theorem permitted_origin (o : Offer) (k : Permitted (mask m o) p q) :
    applyRequest (mask m o) p q = applyRequest m p q := by
  rw [accepted k,accepted ((permitted_mask o).mp k).1]
  rfl

def block (s : Signature n) (j : Job n) :=
  mask j.mem (budget s j j.input.2)

theorem sees (s : Signature n) (j : Job n) :
    offer (block s j) j.req = rightsOf s j :=
  live_rights _ _ _

theorem permitted_exactly (a : Audit.Batch n) (t : Term n) (j : Job n) (q : Route) :
    Permitted (block (normalize t) j) j.req q ↔ Mandate a t j q := by
  rw [← offer_iff,sees,justified a]

theorem route_allowed (h : Admitted c t) (j : Job n)
    (e : (choose a c t j).route ≠ .refuse) :
    Mandate a t j (choose a c t j).route := by
  rw [dispatches a h] at e ⊢
  apply (justified _ _ _ _).mp
  rw [any_route]
  generalize rightsOf (normalize t) j = o at *
  rcases o with ⟨x,y⟩
  cases x <;> cases y <;> first | rfl | exact (e rfl).elim

theorem available (a : Audit.Batch n) (h : Admitted c t) (j : Job n) :
    (choose a c t j).route ≠ .refuse ↔ ∃ q, Mandate a t j q := by
  constructor
  · exact fun v => ⟨_,route_allowed h _ v⟩
  · rintro ⟨q,k⟩
    rw [dispatches a h,← sees]
    exact pick_support (due.mpr ⟨q,(permitted_exactly _ _ _ _).mpr k⟩)

theorem barred (o : Offer) (p : Request) (r : Route) (m : Memory) :
    applyRequest (mask m o) p r = Record.reject ∨
    (perform o r = true ∧ applyRequest (mask m o) p r = applyRequest m p r) := by
  cases e : perform (offer (mask m o) p) r
  · exact .inl (refused fun k => Bool.noConfusion (e.symm.trans (offer_iff.mpr k)))
  · exact .inr ⟨((permitted_mask _).mp (offer_iff.mp e)).2,permitted_origin _ (offer_iff.mp e)⟩

end Catena.Custody
