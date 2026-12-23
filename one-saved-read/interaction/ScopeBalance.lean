import ScopeAuthority

/-! The operational collector charges each exchange and debits at
    first use. The relational ledger sums query weights and counts
    actual writes to the claim cell. Both enforce the same budget. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def addProbe (p : Audit.Price n) (i : Fin n) (b : Audit.Bill) : Audit.Bill :=
  ⟨p.units i + b.work,p.rounds i + b.time⟩

def collect (p : Audit.Price n) : Probes n → Audit.Bill → Audit.Bill
  | [],b => b
  | (i,_) :: rest,b => addProbe p i (collect p rest b)

def tariff (p : Audit.Price n) (x : Moment n) :=
  collect p x.queries ⟨x.fixed,x.fixed⟩

def Economical (c : Audit.Terms n) (j : Job n) (r : Entry n) :=
  r.charge = tariff c.price r.moment ∧
  Audit.Within r.charge (c.limit j.input) ∧
  r.debit = cost r.moment.events ∧ count r.moment.events = r.debit ∧
  r.debit + remaining r.post = remaining j.mem ∧
  (r.moment.events ≠ [] → claim r.post ≠ 0)

def Balanced (c : Audit.Terms n) (j : Job n) (r : Entry n) :=
  r.charge = r.moment.meter c.price ∧
  r.charge.work ≤ (c.limit j.input).work ∧ r.charge.time ≤ (c.limit j.input).time ∧
  count r.moment.events + remaining r.post = remaining j.mem ∧
  count r.moment.events = r.debit ∧
  ((r.moment.events = [] ∧ r.debit = 0) ∨
    (r.moment.events ≠ [] ∧ r.debit = 1 ∧ remaining r.post = 0))

theorem tariff_eq (p : Audit.Price n) (x : Moment n) : tariff p x = x.meter p := by
  unfold tariff Moment.meter
  induction x.queries with
  | nil => simp [collect]
  | cons v xs ih => simp only [collect,ih,List.map_cons,List.sum_cons,addProbe,Nat.add_left_comm]

theorem nothing (m : Memory) : remaining m = 0 ↔ claim m ≠ 0 := by
  simp [remaining]

theorem conservation_iff (c : Audit.Terms n) (j : Job n) (r : Entry n) :
    Economical c j r ↔ Balanced c j r := by
  rw [Economical,tariff_eq,Balanced]
  constructor
  · rintro ⟨a,⟨l,u⟩,e,v,k,f⟩
    refine ⟨a,l,u,by rw [v,k],v,?_⟩
    cases z : r.moment.events with
    | nil => exact .inl ⟨rfl,by rw [e,z];rfl⟩
    | cons b bs =>
      have m : r.moment.events ≠ [] := by rw [z];intro h;contradiction
      exact .inr ⟨by intro h; contradiction,by rw [e,z];rfl,(nothing _).mpr (f m)⟩
  · rintro ⟨a,l,u,k,v,m⟩
    rw [v] at k
    refine ⟨a,⟨l,u⟩,?_,v,k,?_⟩
    · rcases m with ⟨h,d⟩|⟨h,d,_⟩
      · rw [h,d];rfl
      · rw [d]
        cases e : r.moment.events
        · exact (h e).elim
        · rfl
    · intro g
      exact (nothing _).mp ((m.resolve_left fun y => g y.1).2.2)

theorem bounded_price (p : Audit.Price n) (x : Moment n) (zs : Probes n)
    (h : x.queries <+: zs) :
    Audit.Within (x.meter p) (Audit.pay p (zs.map Prod.fst)) := by
  have k : x.fixed ≤ 3 := by cases x <;> simp only [Moment.fixed] <;> decide
  have t := (h.map Prod.fst).sublist
  have l := Audit.less_sum t p.units
  have u := Audit.less_sum t p.rounds
  simp only [List.map_map,Function.comp_def] at l u
  simp only [Moment.meter,Audit.pay,Audit.Within,List.map_map,Function.comp_def]
  exact ⟨Nat.add_le_add k l,Nat.add_le_add k u⟩

theorem conserve (h : Admitted c t) (v : Path a c t j r) : Economical c j r := by
  obtain ⟨u,f,_⟩ := along _ _ _ v.1
  have eq := v.2
  rw [eq,Economical,tariff_eq]
  exact ⟨rfl,Audit.within_trans (bounded_price _ _ _ u) (paid h a j).1,
    rfl,single_debit f,(conservation f).1,fun e => (charged f e).2⟩

end Catena.Custody
