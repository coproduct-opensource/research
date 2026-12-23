import ScopeLower

/-! An instruction emits at most one visible block access. Thus no
    requested sequence prefix can fall strictly between observable
    instruction boundaries. The proof works for arbitrary terminating
    programs in the modeled instruction set. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

theorem least_cut {us vs ys : List Access}
    (start : us <+: xs) (later : xs ≠ us) (finish : xs <+: ys)
    (middle : vs <+: ys) (bound : vs.length ≤ us.length + 1) : vs <+: xs := by
  have lt := Nat.lt_of_le_of_ne start.length_le (fun k => later (start.eq_of_length k).symm)
  refine (List.prefix_or_prefix_of_prefix middle finish).elim id fun x => ?_
  have e := x.eq_of_length_le (Nat.le_trans bound lt)
  exact e ▸ List.prefix_rfl

theorem read_size (m : Memory) (z : Arm.Core) (i k : Nat) :
    (Arm.load m z i k).events.length ≤ z.events.length + 1 := by
  change (z.events ++ if k < 8 then [] else [Access.read k _]).length ≤ _
  rw [List.length_append]
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

theorem write_size (z : Arm.Core) (i k : Nat) :
    (Arm.store z i k).events.length ≤ z.events.length + 1 := by
  rw [Arm.store,List.length_append]
  exact Nat.le_refl _

theorem any_boundary {s : Arm.Core} {ops : List Arm.Op} {fuel : Nat} {out : Output}
    (h : Arm.run m fuel ops s = some out)
    (p : s.events <+: xs) (q : xs <+: out.events) :
    ∃ k, k ≤ fuel ∧ Arm.sample m k ops s = some xs := by
  induction fuel generalizing s ops with
  | zero => contradiction
  | succ fuel ih =>
    by_cases e : xs = s.events
    · exact ⟨0,Nat.zero_le _,congrArg some e.symm⟩
    have next {t : Arm.Core} {ys : List Arm.Op} (k : Arm.run m fuel ys t = some out)
        (d : t.events.length ≤ s.events.length + 1) :
        ∃ b, b ≤ fuel ∧ Arm.sample m b ys t = some xs :=
      ih k (least_cut p e q (Arm.advances k) d)
    suffices ∃ b, b ≤ fuel ∧ Arm.sample m (b+1) ops s = some xs by
      obtain ⟨b,k,v⟩ := this
      exact ⟨_,Nat.succ_le_succ k,v⟩
    cases ops with
    | nil => contradiction
    | cons op rest =>
      cases op <;> simp only [Arm.run,Arm.sample,Arm.step,Function.comp_apply,Option.some.injEq] at h ⊢
      all_goals try split at h <;> rename_i l <;> simp only [l,ite_true]
      all_goals first
        | contradiction
        | exact next h (read_size ..)
        | exact next h (write_size ..)
        | exact next h (Nat.le_succ _)
        | subst out; exact (e (p.eq_of_length_le q.length_le).symm).elim

theorem stop_complete (ok : Arm.bind imageBytes = true)
    (t : Term n) (j : Job n) (s : Arm.Core) (x : Trace n)
    (p : Cut (prepare t j x) j.req x.route xs) :
    ∃ k, k ≤ 59 ∧
      stopAt imageBytes (prepare t j x) j.req (code x.route) s k = some xs := by
  have h := Arm.implements (prepare t j x) j.req (code x.route) s
  rw [commit,parses] at h
  obtain ⟨k,d,v⟩ := any_boundary h List.nil_prefix p
  exact ⟨k,d,by rw [stopAt,(Arm.bound _).mp ok];exact v⟩

end Catena.Custody
