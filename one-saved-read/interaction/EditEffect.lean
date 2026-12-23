import EditTerms

/-! Project every payload read and every write in program order. Control words are private to the custodian. A partial trace carries the actual memory at that cut, without inferring completion from a reservation. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}

inductive Access where
  | read (slot : Nat) (value : Word)
  | write (slot : Nat) (value : Word)
  deriving DecidableEq

open Access

structure Output where
  answer : Word
  events : List Access
  deriving DecidableEq

def put (m : Memory) (i : Nat) (v : Word) : Memory :=
  fun j => if j = i then v else m j

def applyOne (m : Memory) : Access → Memory
  | .read .. => m
  | .write i v => put m i v

def applyAll (m : Memory) (xs : List Access) : Memory := xs.foldl applyOne m

theorem at_slot : put m i v i = v := ite_eq_left rfl

theorem untouched (e : i ≠ j) : put m j v i = m i := ite_eq_right e

theorem segment (m : Memory) (xs ys : List Access) :
    applyAll m (xs ++ ys) = applyAll (applyAll m xs) ys := List.foldl_append

def reserve (p : Request) (q : Route) : List Access :=
  [write 6 (code q), write 12 p.generation,write 13 p.index,write 14 p.value]

def cloneFirst (m : Memory) : List Access := [read 8 (m 8),write 10 (m 8)]
def cloneNext (m : Memory) : List Access := [read 9 (m 9),write 11 (m 9)]

def duplicate (m : Memory) : List Access :=
  cloneFirst m ++ (if extent m = 1 then [] else cloneNext m)

def replacement (base : Nat) (p : Request) :=
  write (base + p.index.toNat) p.value

def edit (m : Memory) (p : Request) : Route → List Access
  | .refuse => []
  | .share => [replacement 8 p]
  | .copy => duplicate m ++ [replacement 10 p]

def finish (q : Route) := write 7 (code q)

def changes (m : Memory) (p : Request) (q : Route) :=
  reserve p q ++ edit m p q ++ [finish q]

def reject : Output := ⟨0,[]⟩

def allowed (m : Memory) (p : Request) (q : Route) : Output :=
  ⟨code q,changes m p q⟩

def applyRequest (m : Memory) (p : Request) (q : Route) : Output :=
  if perform (offer m p) q then allowed m p q else reject

def commit (m : Memory) (p : Request) (raw : Word) := applyRequest m p (parse raw)

def after (m : Memory) (p : Request) (q : Route) :=
  applyAll m (applyRequest m p q).events

theorem accepted (good : Permitted m p q) : applyRequest m p q = allowed m p q :=
  ite_eq_left (offer_iff.mpr good)

theorem refused (lost : ¬Permitted m p q) : applyRequest m p q = reject :=
  ite_eq_right (mt offer_iff.mp lost)

theorem answer_iff : (applyRequest m p q).answer ≠ 0 ↔ Permitted m p q := by
  rw [applyRequest]
  split
  · rename_i test
    have good := offer_iff.mp test
    exact ⟨fun _ => good,fun _ => (supported q).mpr good.1⟩
  · rename_i test
    exact ⟨fun e => False.elim (e rfl),fun h => False.elim (test (offer_iff.mpr h))⟩

theorem denied_memory (lost : ¬Permitted m p q) : after m p q = m := by
  rw [after,refused lost]
  rfl

theorem late (spent : claim m ≠ 0) : applyRequest m p q = reject :=
  refused (fun h => spent h.2.1.1)

end Catena.Interaction.Storage.Record
