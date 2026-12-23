import ColumnBytes

/-! Invert every successful read, including reads from untrusted records. The unique preimage result also excludes alternate encodings of an accepted instruction word. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Relay.Guard

variable {n : Nat}
open Tape

theorem decoded_low {x : Nat} {bs tail : Bytes} (h : takeLow n bs = some (x,tail)) :
    x < 256^n ∧ bs = emitLow n x tail := by
  induction n generalizing bs x with
  | zero =>
    cases h
    exact ⟨Nat.lt_succ_self _,rfl⟩
  | succ n ih =>
    cases bs with
    | nil => contradiction
    | cons b rest =>
      rw [takeLow] at h
      cases eq : takeLow n rest with
      | none => rw [eq] at h; contradiction
      | some p =>
        obtain ⟨a,r⟩ := p
        rw [eq] at h
        cases h
        obtain ⟨less,rfl⟩ := ih eq
        have digit : b.toNat < 256 := b.toNat_lt
        have div : (b.toNat+256*a)/256 = a := by
          rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt digit,Nat.zero_add]
        refine ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mp (div.symm ▸ less),?_⟩
        rw [emitLow,div]
        have low : UInt8.ofNat (b.toNat + 256*a) = b := by
          apply UInt8.toNat_inj.mp
          change (b.toNat + 256*a) % 256 = b.toNat
          rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt digit]
        rw [low]

theorem read_le {x : UInt32} {bs tail : Bytes} :
    le32.read bs = some (x,tail) ↔ bs = le32.push x tail := by
  refine ⟨?_,fun eq => eq.symm ▸ le32.round _ _⟩
  intro h
  change (takeLow 4 bs).map (fun p => (UInt32.ofNat p.1,p.2)) = _ at h
  obtain ⟨⟨m,t⟩,eq,same⟩ := Option.map_eq_some_iff.mp h
  cases same
  obtain ⟨low,rfl⟩ := decoded_low eq
  change emitLow 4 m t = emitLow 4 (UInt32.ofNat m).toNat t
  rw [UInt32.toNat_ofNat',Nat.mod_eq_of_lt low]

end Catena.Interaction.Relay.Guard
