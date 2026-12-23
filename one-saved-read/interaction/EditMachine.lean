import EditFlow

/-! The assembly checks the generation, grant, lease, both journal words, logical range and approval under the same custody as the write. Every raw selector is covered. No assumption of a correct front end is needed for safety. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record.Arm

open Tape
variable {m : Memory} {p : Request} {raw : Word} {s : Core}
variable {ops : List Op} {k n : Nat} {result : Output}

theorem together (m : Memory) (p : Request) (next : Option Output) :
    condition m p next = if current m p then next else some reject := by
  have factor (a b : Bool) : (if a && b then next else some reject) =
      if a then (if b then next else some reject) else some reject := by
    cases a <;> cases b <;> rfl
  simp only [condition,current,Bool.and_assoc,factor]

theorem no_use (h : current m p = false) (q : Route) :
    applyRequest m p q = reject := by
  exact refused fun ok => Bool.noConfusion (h.symm.trans (current_iff.mpr ⟨ok.2.1,ok.2.2.1⟩))

theorem by_index (h : Valid m p) :
    inPlace p = some (allowed m p .share) ∧ backup m p = some (allowed m p .copy) := by
  rcases range h with ⟨l,e⟩|⟨l,e⟩|⟨l,e⟩ <;>
    simp only [inPlace,backup,editPrivate,allowed,changes,edit,replacement,
      duplicate,l,decide_eq_true_eq,← UInt32.toNat_inj,e] <;> exact ⟨rfl,rfl⟩

theorem routes (k : current m p = true) (raw : Word) :
    choose m p raw = some (commit m p raw) := by
  have reach := (current_iff.mp k).2
  rw [commit,choose,parse]
  simp only [decide_eq_true_eq]
  split
  · rw [(by_index reach).1]
    by_cases yes : shareRight m = 1 <;> simp [applyRequest,perform,offer,k,yes]
  · split
    · rw [(by_index reach).2]
      by_cases yes : copyRight m = 1 <;> simp [applyRequest,perform,offer,k,yes]
    · rfl

theorem implements (m : Memory) (p : Request) (raw : Word) (s : Core) :
    run m 59 routine (initial p raw s) = some (commit m p raw) := by
  rw [path,screen,together]
  cases k : current m p with
  | true => exact routes k raw
  | false => rw [commit,no_use k];rfl

variable {bs : Bytes}

theorem machine (ok : bind bs = true) (m : Memory) (p : Request) (raw : Word) (s : Core) :
    execute bs m p raw s = some (commit m p raw) := by
  rw [execute,(bound bs).mp ok]
  exact implements m p raw s

theorem interruption (m : Memory) (p : Request) (raw : Word) (s : Core) (k : Nat) :
    ∃ xs, sample m k routine (initial p raw s) = some xs ∧ Cut m p (parse raw) xs :=
  prefixes (implements m p raw s) k

end Catena.Interaction.Storage.Record.Arm
