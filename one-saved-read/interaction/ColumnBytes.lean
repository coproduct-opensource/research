import Tape

/-! One little-endian format for the input, the returned word and machine instructions. The parser consumes four bytes per word. No short value is accepted or extended. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Relay.Guard

variable {n : Nat}
open Tape

def emitLow : Nat → Nat → Bytes → Bytes
  | 0,_,tail => tail
  | n+1,x,tail => UInt8.ofNat x :: emitLow n (x/256) tail

def takeLow : Nat → Bytes → Option (Nat × Bytes)
  | 0,tail => some (0,tail)
  | _+1,[] => none
  | n+1,b::rest => do
    let (hi,tail) ← takeLow n rest
    return (b.toNat + 256*hi,tail)

theorem round_low (x n : Nat) (tail : Bytes) (h : x < 256^n) :
    takeLow n (emitLow n x tail) = some (x,tail) := by
  induction n generalizing x with
  | zero =>
    have z : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst x
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have small : x/256 < 256^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h
    simp only [emitLow,takeLow,ih _ small,Option.bind_eq_bind,Option.bind_some,UInt8.toNat_ofNat']
    change some (x%256 + 256 * (x/256),tail) = _
    rw [Nat.mod_add_div]

def le32 : Codec UInt32 where
  push w := emitLow 4 w.toNat
  read bytes := (takeLow 4 bytes).map fun p => (UInt32.ofNat p.1,p.2)
  round w tail := by
    rw [round_low _ _ _ w.toNat_lt,Option.map_some]
    simp only [UInt32.ofNat_toNat]

def bytesOf (a : UInt32) := le32.push a []

theorem four_bytes (a : UInt32) : (bytesOf a).length = 4 := rfl

theorem unambiguous (a b : UInt32) : bytesOf a = bytesOf b ↔ a = b :=
  Tape.injective _ _ _

end Catena.Interaction.Relay.Guard
