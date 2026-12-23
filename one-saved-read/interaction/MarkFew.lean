import MarkTie

/-! At the minimum alphabet size even two arbitrary recodings
cannot suffice. A third operation can be reversible. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Dye Ink

abbrev Probe := request (P:=layers) true
abbrev Inputs := branches (P:=layers) true

def bias (r : Op) : Transfer card Inputs Probe :=
  fun d => deliver (B:=card) (P:=layers) (p:=true) (chosen r d)

theorem compatible (r : Op) : Commutes (bias r) r := by
  intro d
  refine Eq.trans ?_ (via (P:=layers) (p:=true) (B:=card) (X:=card) (chosen r d) r).symm
  exact congrArg (deliver (P:=layers) (p:=true) (B:=card))
    (settles r _ _ _ (siblings d blank red) (siblings d blank blue))

theorem compatible_move (r t : Op) (k : see t blank ≠ blank) : Commutes (bias r) t := by
  intro d
  refine Eq.trans ?_ (via (P:=layers) (p:=true) (B:=card) (X:=card) (chosen r d) t).symm
  apply congrArg (deliver (P:=layers) (p:=true) (B:=card))
  have r1 := squashed k (siblings d blank blue)
  have r2 := squashed k (siblings d blank red)
  change settle r (own t (fields d blank)) (own t (fields d red)) (own t (fields d blue)) =
    own t (settle r (fields d blank) (fields d red) (fields d blue))
  unfold settle
  rw [ite_eq_left r1]
  split
  · rfl
  · split <;> first | rfl | exact r2

def markOne (c : Ink) : Hidden :=
  through (relabel (P:=layers) true (against c))
    (paint (X:=Inputs) (shades true) (fun x => x.val))

theorem colourOf (c i : Ink) : fields (markOne c) i = hidden (against c i) := by
  let d := paint (X:=Inputs) (shades true) (fun x => x.val)
  have s (j : Ink) : d.read true (branch (P:=layers) true true j) = hidden j := by
    have t := here (X:=Inputs) (shades true) (fun x => x.val) (branch (P:=layers) true true j)
    exact t.trans (congrArg hidden (branch_here (P:=layers) true j))
  exact (congrArg (d.read true) (relabel_p (P:=layers) true (against c) i)).trans (s _)

theorem single_out (r : Op) (c : Ink) : chosen r (markOne c) = b := by
  unfold chosen
  rw [colourOf,colourOf,colourOf]
  cases c <;> simp [against,hidden,settle]

theorem no_bias (r : Op) (f : Map Probe Inputs) : bias r ≠ wires f := by
  intro h
  let z := f.read true (asked (P:=layers) true)
  let c : Ink := z.val
  let d := markOne c
  have v := congrArg (fun g : Transfer card Inputs Probe => (g d).read true (asked (P:=layers) true)) h
  have right : d.read true z = a := by
    have q : d.read true (branch (P:=layers) true true c) = hidden (against c c) := colourOf c c
    exact (congrArg (d.read true) (branch_label (P:=layers) true true z).symm).trans
      (q.trans (by simp [against,hidden]; rfl))
  have left : (bias r d).read true (asked (P:=layers) true) = b :=
    (delivered (B:=card) (P:=layers) (p:=true) (chosen r d)).trans (single_out r c)
  exact absurd (left.symm.trans (v.trans right)) (by decide : b ≠ a)

theorem two_fail (r t : Op) : ¬ Sufficient [r,t] := by
  intro ok
  obtain ⟨u,m,k⟩ := moves ok
  have bad (s : Op) (p : Pass [r,t] (bias s)) : False := by
    obtain ⟨f,h,_⟩ := (test_character _).mp ok _ p
    exact no_bias _ _ h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · apply bad t
    intro w mem
    simp at mem
    rcases mem with rfl | rfl
    · exact compatible_move _ _ k
    · exact compatible _
  · apply bad r
    intro w mem
    simp at mem
    rcases mem with rfl | rfl
    · exact compatible _
    · exact compatible_move _ _ k

theorem necessary (R : Tests card) (ok : Sufficient R) : 3 ≤ R.length := by
  cases R with
  | nil =>
    obtain ⟨_,h,_⟩ := moves ok
    contradiction
  | cons r rs =>
    cases rs with
    | nil => exact False.elim (at_least_two ok r (fun _ m => .inr (by simpa using m)))
    | cons s tail =>
      cases tail with
      | nil => exact False.elim (two_fail r s ok)
      | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

theorem optimal_kit :
    Sufficient kit ∧ kit.length = 3 ∧ Reversible spin ∧
    ∀ R : Tests card, Sufficient R →
      kit.length ≤ R.length ∧ ∀ u, ¬ (∀ t ∈ R, Reversible t ∨ t = u) :=
  ⟨three_suffice,rfl,undo,fun _ ok => ⟨necessary _ ok,at_least_two ok⟩⟩

end Catena.Marks
