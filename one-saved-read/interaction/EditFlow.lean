import EditCut

/-! A symbolic execution of the fixed instruction list. The checks below describe actual branches. Raw selectors and all other words are unconstrained. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record.Arm

open Tape
variable {m : Memory} {p : Request} {raw : Word} {s : Core}
variable {ops : List Op} {k n : Nat} {result : Output}

open Access

def endAt (p : Request) (q : Route) (i : Nat) (xs : List Access) :
    Option Output :=
  some ⟨code q,reserve p q ++ xs ++ [write i p.value,finish q]⟩

def inPlace (p : Request) :=
  if decide (p.index = 0) then endAt p .share 8 []
  else endAt p .share 9 []

def editPrivate (p : Request) (xs : List Access) :=
  if decide (p.index = 0) then endAt p .copy 10 xs
  else endAt p .copy 11 xs

def backup (m : Memory) (p : Request) :=
  if decide (extent m = 1) then editPrivate p (cloneFirst m)
  else editPrivate p (cloneFirst m ++ cloneNext m)

def choose (m : Memory) (p : Request) (r : Word) :=
  if decide (r = 1) then
    if decide (shareRight m = 1) then inPlace p else some reject
  else if decide (r = 2) then
    if decide (copyRight m = 1) then backup m p else some reject
  else some reject

def condition (m : Memory) (p : Request) (next : Option Output) :=
  if decide (name m = p.generation) then
    if decide (held m = 1) then
      if decide (live m = 1) then
        if decide (claim m = 0) then
          if decide (receipt m = 0) then
            if decide ((extent m).toNat < 3) then
              if decide (p.index.toNat < (extent m).toNat) then next
              else some reject
            else some reject
          else some reject
        else some reject
      else some reject
    else some reject
  else some reject

def screen (m : Memory) (p : Request) (r : Word) := condition m p (choose m p r)

/-- Exact state on arrival at instruction 20. -/
def cleared (m : Memory) (p : Request) (raw : Word) (s : Core) :=
  let a := initial p raw s
  let b := update (update (update (update (update a 5 (m 0)) 5 (m 1)) 5 (m 2)) 5 (m 6)) 5 (m 7)
  compare (update b 6 (m 3)) p.index (m 3)

def select (m : Memory) (p : Request) (raw : Word) (s : Core) :=
  run m 39 (routine.drop 20) (cleared m p raw s)

set_option maxRecDepth 4096 in
theorem first (m : Memory) (p : Request) (raw : Word) (s : Core) :
    run m 59 routine (initial p raw s) = condition m p (select m p raw s) := by rfl

def approvedPath (m : Memory) (p : Request) (raw : Word) (s : Core) (r : Nat) :=
  run m (if r = 1 then 37 else 35) (routine.drop (if r = 1 then 22 else 28))
    (compare (cleared m p raw s) raw (UInt32.ofNat r))

theorem select_path (m : Memory) (p : Request) (raw : Word) (s : Core) :
    select m p raw s =
      if decide (raw = 1) then approvedPath m p raw s 1 else
      if decide (raw = 2) then approvedPath m p raw s 2 else some reject := by rfl

set_option maxRecDepth 4096 in
theorem for_share (m : Memory) (p : Request) (s : Core) :
    approvedPath m p 1 s 1 =
      if decide (shareRight m = 1) then inPlace p else some reject := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem for_copy (m : Memory) (p : Request) (s : Core) :
    approvedPath m p 2 s 2 =
      if decide (copyRight m = 1) then backup m p else some reject := by rfl

theorem path (m : Memory) (p : Request) (raw : Word) (s : Core) :
    run m 59 routine (initial p raw s) = screen m p raw := by
  rw [first,select_path,screen,choose]
  split
  · rename_i e
    obtain rfl := of_decide_eq_true e
    rw [for_share]
  · split
    · rename_i e
      obtain rfl := of_decide_eq_true e
      rw [for_copy]
    · rfl

end Catena.Interaction.Storage.Record.Arm
