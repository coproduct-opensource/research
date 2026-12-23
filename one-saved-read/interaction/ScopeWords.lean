import ScopeParallel

/-! Length-delimited finite lists of paid instructions. The bound is
    for this wire version. The compiler theorem does not need it. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat}

def Fits (n : Nat) := n < 256

def pack (xs : Audit.Tape n) := xs.map fun i => i.val.toUInt8

def unpack (n : Nat) : List UInt8 → Option (Audit.Tape n)
  | [] => some []
  | i :: js =>
    if h : i.toNat < n then (unpack n js).map (fun xs => (⟨i.toNat,h⟩ : Fin n) :: xs)
    else Option.none

theorem byte {k : Nat} (h : k < 256) : k.toUInt8.toNat = k :=
  UInt8.toNat_ofNat_of_lt h

theorem positions (h : Fits n) (xs : Audit.Tape n) :
    unpack n (pack xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have q := byte (Nat.lt_trans i.isLt h)
    have k : i.val.toUInt8.toNat < n := q.symm ▸ i.isLt
    change unpack n (i.val.toUInt8 :: pack xs) = _
    rw [unpack,dite_eq_left k,ih]
    exact congrArg (fun z => some (z :: xs)) (Fin.ext q)

def row (xs : Audit.Tape n) := xs.length.toUInt8 :: pack xs
def payload (s : Audit.Plan n) := (List.finRange n).flatMap fun i => row (s i)

def fetch (n : Nat) : Nat → List UInt8 → Option (Audit.Tape n)
  | _,[] => Option.none
  | 0,k :: xs => unpack n (xs.take k.toNat)
  | i+1,k :: xs => fetch n i (xs.drop k.toNat)

theorem fits_row (h : Fits n) {xs : Audit.Tape n} (d : xs.Nodup) :
    (pack xs).length = xs.length.toUInt8.toNat := by
  have k := Audit.count_subset (ys:=List.finRange n) d (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at k
  rw [pack,List.length_map,byte (Nat.lt_of_le_of_lt k h)]

theorem step_row (h : Fits n) (s : Audit.Plan n) (k : Audit.Form s)
    (js : Audit.Tape n) (i : Nat) (j : Fin n) (e : (js.drop i).head? = some j) :
    fetch n i (js.flatMap fun z => row (s z)) = some (s j) := by
  induction js generalizing i with
  | nil => cases i <;> contradiction
  | cons b js ih =>
    rw [List.flatMap_cons,row,List.cons_append]
    cases i with
    | zero =>
      have r : b = j := Option.some.inj e
      rw [fetch,List.take_left' (fits_row h (k.once _)),positions h,r]
    | succ i =>
      rw [fetch,List.drop_left' (fits_row h (k.once _))]
      exact ih i e

theorem slot {X : Type} (xs : List X) (i : Nat) (h : i < xs.length) :
    (xs.drop i).head? = some xs[i] := by
  induction xs generalizing i with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem found (h : Fits n) (s : Audit.Plan n) (k : Audit.Form s) (j : Fin n) :
    fetch n j.val (payload s) = some (s j) := by
  apply step_row h s k
  have a : j.val < (List.finRange n).length := by rw [List.length_finRange]; exact j.isLt
  rw [slot _ _ a,List.getElem_finRange]
  rfl

end Catena.Custody
