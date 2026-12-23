import ReviewReduction

/-! Metered work, serial latency, probes and permitted views.
    Issuing one handle, checking it and returning a verdict cost one
    each. A probe pays for the service, transfer and comparison. -/
namespace Catena.Audit

open Federation
variable {n : Nat}

structure Price (n : Nat) where
  fee : Fin n → Nat
  lag : Fin n → Nat

structure Bill where
  work : Nat
  time : Nat
  deriving Repr, DecidableEq

def Price.units (c : Price n) (i : Fin n) := 1 + work right + 1 + c.fee i
def Price.rounds (c : Price n) (i : Fin n) := 1 + Federation.rounds right + 1 + c.lag i

def pay (c : Price n) (xs : Tape n) : Bill :=
  ⟨3 + (xs.map c.units).sum,3 + (xs.map c.rounds).sum⟩

def Within (x y : Bill) := x.work ≤ y.work ∧ x.time ≤ y.time

theorem less_sum {xs ys : Tape n} (u : xs.Sublist ys) (g : Fin n → Nat) :
    (xs.map g).sum ≤ (ys.map g).sum := by
  induction u with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

theorem cheaper (c : Price n) {xs ys : Tape n} (u : xs.Sublist ys) :
    Within (pay c xs) (pay c ys) :=
  ⟨Nat.add_le_add_left (less_sum u _) _,Nat.add_le_add_left (less_sum u _) _⟩

theorem within_trans {x y z : Bill} (i : Within x y) (j : Within y z) :
    Within x z := ⟨Nat.le_trans i.1 j.1,Nat.le_trans i.2 j.2⟩

inductive Reader where
  | dispatch | review | client
  deriving DecidableEq, Repr

/-- The dispatch log has the handle. The reviewer sees the entire
    exchange. The client sees only the final verdict. -/
def Secret (d : Desk n) (w v : Input n) : Reader → Prop
  | .dispatch => d.give w.1 = d.give v.1
  | .review => Hides d w v
  | .client => ∀ {xs ys x y}, d.run w xs x → d.run v ys y → x = y

theorem client {a : Batch n} {d : Desk n} (h : Correct a d) (w v : Input n) :
    Secret d w v .client ↔ w.2 = v.2 := by
  constructor
  · intro e
    obtain ⟨_,_,r⟩ := d.returns w
    obtain ⟨_,_,k⟩ := d.returns v
    exact (reply h r).symm.trans ((e r k).trans (reply h k))
  · intro e _ _ _ _ r k
    exact (reply h r).trans (e.trans (reply h k).symm)

structure Terms (n : Nat) where
  price : Price n
  limit : Input n → Bill
  grant : Input n → Fin n → Bool
  privatePair : Input n → Input n → Reader → Bool

def Covers (c : Terms n) (w : Input n) (xs : Tape n) :=
  Within (pay c.price xs) (c.limit w) ∧ ∀ i ∈ xs, c.grant w i = true

def Meets (a : Batch n) (c : Terms n) (d : Desk n) :=
  Correct a d ∧ (∀ {w xs y}, d.run w xs y → Covers c w xs) ∧
  ∀ w v k, c.privatePair w v k = true → Secret d w v k

/-- A semantic comparison independent of the table representation.
    Universal cost guarantees on each input transfer right to left. -/
def AtMost (c : Price n) (d e : Desk n) :=
  (∀ {w v k}, Secret e w v k → Secret d w v k) ∧
  ∀ {w xs y}, d.run w xs y → ∃ ys z, e.run w ys z ∧ Within (pay c xs) (pay c ys)

theorem trans {c : Price n} {d e f : Desk n}
    (u : AtMost c d e) (v : AtMost c e f) : AtMost c d f := by
  refine ⟨fun k => u.1 (v.1 k),?_⟩
  intro w xs y t
  obtain ⟨_,_,r,i⟩ := u.2 t
  obtain ⟨_,_,s,j⟩ := v.2 r
  exact ⟨_,_,s,within_trans i j⟩

theorem view {s : Plan n} {a : Batch n} {d : Desk n} (h : Correct a d)
    (r : Refines s d) (w v : Input n) (k : Reader) :
    Secret (compile s) w v k ↔ Secret d w v k := by
  cases k
  · exact (handle_eq r.form _ _).trans (r.handle _ _)
  · exact r.privacy _ _
  · exact (client (authorized a r.form) _ _).trans (client h _ _).symm

theorem least {s : Plan n} {w : Input n} {xs : Tape n} {y : Bool} (f : Form s)
    (k : (compile s).run w xs y) : tape s w = xs :=
  congrArg Prod.fst ((compiled f _ _ _).mp k)

theorem attain {s : Plan n} (f : Form s) (w : Input n) :
    (compile s).run w (tape s w) w.2 := by
  apply (compiled f _ _ _).mpr
  exact Prod.ext rfl (check_answer ((f.exactClass w.1 _).mpr rfl))

theorem improve {s : Plan n} {a : Batch n} {d : Desk n} {c : Terms n}
    (h : Meets a c d) (r : Refines s d) :
    Meets a c (compile s) ∧ AtMost c.price (compile s) d := by
  have get {w xs y} (k : (compile s).run w xs y) :
      ∃ ys z, d.run w ys z ∧ xs.Sublist ys := (least r.form k) ▸ r.cost w
  refine ⟨⟨authorized a r.form,?_,fun w v k e => (view h.1 r w v k).mpr (h.2.2 w v k e)⟩,
    fun e => (view h.1 r _ _ _).mpr e,?_⟩
  · intro w xs y k
    obtain ⟨_,_,t,u⟩ := get k
    exact ⟨within_trans (cheaper c.price u) (h.2.1 t).1,
      fun i m => (h.2.1 t).2 i (u.subset m)⟩
  · intro w xs y k
    obtain ⟨_,_,t,u⟩ := get k
    exact ⟨_,_,t,cheaper c.price u⟩

end Catena.Audit
