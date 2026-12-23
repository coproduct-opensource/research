import ScopeSlip

/-! Check a receipt against an observable stopping point supplied
    independently. Reconstruct the high-level prefix directly. The
    checker never interprets ARM instructions or runs portable code. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

inductive Point where
  | start
  | issued
  | reads (exchanges : Nat)
  | custody (accesses : Nat)
  | returned
  deriving DecidableEq, Repr

def mark : Moment n → Point
  | .start => .start
  | .issued _ => .issued
  | .reads _ q => .reads q.length
  | .custody _ xs Option.none => .custody xs.length
  | .custody _ _ (some _) => .returned

def seenAt (x : Trace n) (m : Memory) (p : Request) : Point → Moment n
  | .start => .start
  | .issued => .issued x.handle
  | .reads k => .reads x.handle (x.probes.take k)
  | .custody k => .custody x ((applyRequest m p x.route).events.take k) Option.none
  | .returned => .custody x (applyRequest m p x.route).events
      (some (applyRequest m p x.route).answer)

def redo (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n) (pt : Point) :=
  record c.price j.mem (seenAt (choose a c t j) j.mem j.req pt)

theorem marked (x : Trace n) (m : Memory) (p : Request) (y : Moment n)
    (f : Follows x m p y) : seenAt x m p (mark y) = y := by
  cases f with
  | start | issued | exit => rfl
  | reads k => exact congrArg (Moment.reads _) ((initial_iff _ _).mp k)
  | custody k => exact congrArg (fun l => Moment.custody x l Option.none) ((initial_iff _ _).mp k)

theorem always (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n) (pt : Point) :
    Path a c t j (redo a c t j pt) := by
  apply path_at
  cases pt with
  | start => exact .start
  | issued => exact .issued
  | reads _ => exact .reads (List.take_prefix ..)
  | custody _ => exact .custody (List.take_prefix ..)
  | returned => exact .exit

theorem identified (h : Path a c t j r) :
    redo a c t j (mark r.moment) = r := by
  rw [redo,marked _ _ _ _ h.1]
  exact h.2.symm

def forecast (serial : Nat) (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (pt : Point) :=
  encode (receiptOf serial t j (redo a c t j pt))

def approve (serial : Nat) (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (pt : Point) (bs : Bytes) :=
  check c t (emit (normalize t)) && decide (mark (redo a c t j pt).moment = pt) &&
    decide (bs = forecast serial a c t j pt)

theorem exact_receipt (serial : Nat) (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (pt : Point) (bs : Bytes) :
    approve serial a c t j pt bs = true ↔ Fits n ∧ Admitted c t ∧
      ∃ r, Realized a c t j r ∧ mark r.moment = pt ∧ bs = encode (receiptOf serial t j r) := by
  simp only [approve,Bool.and_eq_true_iff,checks,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨b,_,h⟩,g⟩,e⟩
    let z : Arm.Core := ⟨fun _ => 0,false,false,false,[]⟩
    exact ⟨b,h,_,(all_cuts b h a j z _).1.mpr (always _ _ _ _ _),g,e⟩
  · rintro ⟨b,h,r,k,rfl,rfl⟩
    rw [forecast,identified (realization k).2]
    exact ⟨⟨⟨b,trivial,h⟩,rfl⟩,rfl⟩

end Catena.Custody
