import ScopeCoverage

/-! On this admitted deterministic fragment, exact prefix checking,
    resource balance and receipt checking suffice. The full contract
    characterizes the safely stoppable outputs. There is no claim
    that all five tests are logically independent. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

universe u
variable {X : Type u} {E : Experiment n X} {S : Support n}

theorem reconstruct (o : Ordered a c t j r) (b : Economical c j r) (e : Answerable j r) :
    Path a c t j r := by
  refine ⟨o.1,?_⟩
  obtain ⟨_,post⟩ := o
  obtain ⟨bill,_,debit,_⟩ := b
  obtain ⟨_,_,stamp⟩ := e
  rw [tariff_eq] at bill
  cases r with
  | mk x y w d s =>
    change applyAll j.mem x.events = y at post
    change w = x.meter _ at bill
    change d = cost x.events at debit
    change s = witness y x.events at stamp
    subst y w d s
    rfl

def Sufficient (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (E : Experiment n X) :=
  (∀ x, Ordered a c t (E.job x) (E.out x)) ∧
  (∀ x, Economical c (E.job x) (E.out x)) ∧ ∀ x, Answerable (E.job x) (E.out x)

theorem minimal_check (a : Audit.Batch n) (h : Admitted c t) (E : Experiment n X) :
    SecureAt a c t E ↔ Sufficient a c t E :=
  ⟨fun v => ⟨v.protocol,v.resources,v.accounting⟩,
   fun ⟨v,g,b⟩ => on_path h (fun x => reconstruct (v x) (g x) (b x))⟩

theorem verified (a : Audit.Batch n) (h : Admitted c t) (b : Fits n) (E : Experiment n X) :
    SecureAt a c t E ↔ ∀ x, Realized a c t (E.job x) (E.out x) := by
  constructor
  · intro u x
    let z : Arm.Core := ⟨fun _ => 0,false,false,false,[]⟩
    exact ((all_cuts b h a _ z _).1).mpr (reconstruct (u.protocol x) (u.resources x) (u.accounting x))
  · intro k
    exact on_path h fun x => (realization (k x)).2

theorem exact_implementation (a : Audit.Batch n) (h : Admitted c t) (b : Fits n)
    (s : Arm.Core) (e : ExactSupport E S) :
    Checked c (normalize t) (admitted_form h) S ↔
      ∀ x, ∃ k, drive a c t (E.job x) (canonicalDevice t s) k = some (E.out x) := by
  refine (security a h e).symm.trans ((verified a h b E).trans ?_)
  exact forall_congr' fun x =>
    ((all_cuts b h a (E.job x) s (E.out x)).1).trans (all_cuts b h a _ s _).2

theorem safe_substitution {F : Experiment n X} {v : Term n}
    (a : Audit.Batch n) (h : Admitted c t) (l : Admitted c v)
    (e : ExactSupport E S) (f : ExactSupport F S)
    (i : Fin n) (u : Universal.Calls.Isomorphic (normal h) (normal l)) :
    SecureAt a c t E ↔ SecureAt a c v F := by
  have k : normalize t = normalize v := (faithful _ _ _ _ i).mp u
  refine (security a h e).trans (Iff.trans ?_ (security a l f).symm)
  have B : ∀ (p q : Signature n) (x : Audit.Form p.plan) (y : Audit.Form q.plan),
      p = q → (Checked c p x S ↔ Checked c q y S) := by
    rintro p _ x y rfl
    exact Iff.rfl
  exact B _ _ _ _ k

theorem compiler_exact (a : Audit.Batch n) (c : Audit.Terms n) (b : Fits n)
    (d : Audit.Desk n) (r : Audit.Meets a c d) (g : List Offer) :
    ∃ t : Term n, t.guards = g ∧ Admitted c t ∧ Audit.Refines t.plan d ∧
      Audit.AtMost c.price (Audit.compile t.plan) d ∧ Audit.Optimal a c (Audit.compile t.plan) ∧
      ∀ E : Experiment n X, (SecureAt a c t E ↔ ∀ x, Realized a c t (E.job x) (E.out x)) := by
  obtain ⟨p,m,f,u⟩ := Audit.complete r
  exact ⟨⟨p,g⟩,rfl,m,f,u,Audit.optimal _ m,verified a m b⟩

end Catena.Custody
