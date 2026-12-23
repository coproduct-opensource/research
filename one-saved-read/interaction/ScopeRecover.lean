import ScopeJoint

/-! Decode a single retained block. Freshness is checked before a
    new edit. A pending edit is quarantined. A committed edit can be
    recognized after a lost reply without repeating the edit. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

inductive Finding where
  | clear
  | held
  | closed (who : Request) (route : Route)
  deriving DecidableEq

def classify (debit latch : Word) (p : Request) : Finding :=
  if debit = 0 ∧ latch = 0 then .clear
  else if latch = debit ∧ parse debit ≠ .refuse then .closed p (parse debit)
  else .held

def recover (m : Memory) := classify (claim m) (receipt m) (log m)

theorem known (h : Fresh m) : recover m = .clear := ite_eq_left h

theorem frozen (x : claim m ≠ 0) (y : receipt m = 0) :
    recover m = .held := by
  simp only [recover,classify,ite_eq_right (show ¬(claim m = 0 ∧ receipt m = 0)
    from fun h => x h.1)]
  exact ite_eq_right fun h => x (h.1.symm.trans y)

theorem finished (h : Permitted m p q) :
    recover (after m p q) = .closed p q := by
  obtain ⟨l,e,g⟩ := completed h
  rw [recover,l,e,g,classify,parses]
  exact (ite_eq_right (fun v => (supported _).mpr h.1 v.1)).trans
    (ite_eq_left ⟨rfl,h.1⟩)

theorem status (h : Cut m p q xs) (f : Fresh m) :
    recover (applyAll m xs) =
    if xs.isEmpty then .clear else
    if xs = (applyRequest m p q).events then .closed p q else .held := by
  by_cases v : xs = []
  · subst xs; exact known f
  have e : xs.isEmpty = false := by cases xs <;> first | rfl | contradiction
  rw [e,ite_eq_right (by decide : ¬ false = true)]
  split
  · rename_i x
    have k := (began h v).1
    rw [x]
    exact finished k
  · rename_i x
    exact frozen (charged h v).2 (unfinished h x)

def preserve (m s : Memory) := ∀ i, 6 ≤ i → s i = m i

theorem same_recovery {s : Memory} (e : preserve m s) : recover s = recover m := by
  simp only [recover,log,claim,receipt,e 6 (by decide),e 7 (by decide),
    e 12 (by decide),e 13 (by decide),e 14 (by decide)]

theorem later_retry (d : claim m ≠ 0) {s : Memory} (e : preserve m s)
    (v : Offer) (p : Request) (raw : Word) (b : Arm.Core) :
    Arm.execute Arm.image (mask s v) p raw b = some Record.reject ∧
    recover s = recover m := by
  have k : claim s ≠ 0 := fun z => d ((e 6 (by decide)).symm.trans z)
  rw [Arm.machine installed_image,commit]
  exact ⟨congrArg some (late k),same_recovery e⟩

theorem post_retry (v : Path a c t j r) (e : r.moment.events ≠ []) {s : Memory}
    (l : preserve r.post s) (u : Offer) (p : Request) (raw : Word) (b : Arm.Core) :
    r.debit = 1 ∧ Arm.execute Arm.image (mask s u) p raw b = some Record.reject ∧
    recover s = recover r.post := by
  refine ⟨?_,later_retry ((accountable v).2.1 e).2.1 l _ _ _ _⟩
  rw [v.2]
  change cost r.moment.events = 1
  cases k : r.moment.events
  · exact (e k).elim
  · rfl

end Catena.Custody
