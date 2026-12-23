import ScopeRelation

/-! Five equivalences for arbitrary observations, including impossible
    and corrupted ones. Only the protocol comparison needs admission.
    The individual tests are independently specified. Some imply
    parts of others on this deterministic fragment. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def restricted (m : Memory) (i : Nat) : Word :=
  if 6 ≤ i ∧ i < 15 then 0 else m i

def Fence (j : Job n) (r : Entry n) :=
  restricted j.mem = restricted r.post ∧
  (∀ e, e ∈ r.moment.events ∧ touches e → Honors j.mem j.req r.moment.route e)

theorem fence_iff (j : Job n) (r : Entry n) : Respect j r ↔ Fence j r := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨funext fun i => ?_,fun e m => k e m.1 m.2⟩
    unfold restricted
    split
    · rfl
    · rename_i g
      have d : i < 6 ∨ 15 ≤ i := by
        cases Nat.lt_or_ge i 6 with
        | inl v => exact .inl v
        | inr v => exact .inr (Nat.le_of_not_gt fun h => g ⟨v,h⟩)
      exact (h i d).symm
  · rintro ⟨h,k⟩
    refine ⟨fun i t => ?_,fun e m v => k e ⟨m,v⟩⟩
    have e := congrFun h i
    have x : ¬(6 ≤ i ∧ i < 15) := fun v =>
      t.elim (Nat.not_lt_of_ge v.1) (Nat.not_le_of_lt v.2)
    simpa only [restricted,ite_eq_right x] using e.symm

universe u
variable {X : Type u} {E : Experiment n X} {S : Support n}

def Confines (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (E : Experiment n X) :=
  (∀ x, Respect (E.job x) (E.out x)) ∧
  ∀ x y, E.related x y → Conceals a c t (E.job x) (E.out x) (E.job y) (E.out y)

def Separated (c : Audit.Terms n) (s : Signature n) (S : Support n) :=
  ForRows S Fence ∧ ForPairs S (fun j r k z => ¬ Difference c s j r k z)

theorem confinement_iff (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (e : ExactSupport E S) :
    Confines a c t E ↔ Separated c (normalize t) S :=
  and_congr (row_transport e fence_iff)
    (pair_transport e (fun _ _ _ _ => private_iff _ _ _ _ _ _ _))

structure Corresponds (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (s : Signature n) (u : Audit.Form s.plan) (E : Experiment n X) (S : Support n) : Prop where
  authority :
    (∀ x, Authorized a c t (E.job x) (E.out x)) ↔ ForRows S (Contained c s)
  resources :
    (∀ x, Economical c (E.job x) (E.out x)) ↔ ForRows S (Balanced c)
  confinement :
    Confines a c t E ↔ Separated c s S
  protocol :
    (∀ x, Ordered a c t (E.job x) (E.out x)) ↔ ForRows S (Extends c s u)
  accounting :
    (∀ x, Answerable (E.job x) (E.out x)) ↔ ForRows S Recorded

theorem five (a : Audit.Batch n) (h : Admitted c t) (e : ExactSupport E S) :
    Corresponds a c t (normalize t) (admitted_form h) E S :=
  ⟨row_transport e (authority_iff _ _ _),row_transport e (conservation_iff _),
    confinement_iff _ _ _ e,row_transport e (order_iff _ h),row_transport e record_exact⟩

structure SecureAt (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (E : Experiment n X) : Prop where
  authority : ∀ x, Authorized a c t (E.job x) (E.out x)
  resources : ∀ x, Economical c (E.job x) (E.out x)
  confinement : Confines a c t E
  protocol : ∀ x, Ordered a c t (E.job x) (E.out x)
  accounting : ∀ x, Answerable (E.job x) (E.out x)

structure Checked (c : Audit.Terms n) (s : Signature n) (u : Audit.Form s.plan)
    (S : Support n) : Prop where
  authority : ForRows S (Contained c s)
  resources : ForRows S (Balanced c)
  confinement : Separated c s S
  protocol : ForRows S (Extends c s u)
  accounting : ForRows S Recorded

theorem security (a : Audit.Batch n) (h : Admitted c t) (e : ExactSupport E S) :
    SecureAt a c t E ↔ Checked c (normalize t) (admitted_form h) S := by
  have k := five a h e
  exact ⟨fun x => ⟨k.authority.mp x.authority,k.resources.mp x.resources,
    k.confinement.mp x.confinement,k.protocol.mp x.protocol,k.accounting.mp x.accounting⟩,
    fun x => ⟨k.authority.mpr x.authority,k.resources.mpr x.resources,
      k.confinement.mpr x.confinement,k.protocol.mpr x.protocol,k.accounting.mpr x.accounting⟩⟩

theorem on_path (h : Admitted c t) (p : ∀ x, Path a c t (E.job x) (E.out x)) :
    SecureAt a c t E :=
  ⟨fun x => authorize h (p x),fun x => conserve h (p x),
    ⟨fun x => respects (p x),fun x y _ => paired h (p x) (p y)⟩,
    fun x => ordered (p x),fun x => accountable (p x)⟩

end Catena.Custody
