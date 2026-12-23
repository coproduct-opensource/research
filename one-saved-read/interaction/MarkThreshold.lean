import MarkMajority

/-! A ballot cannot arise by reading one input unless the palette
already identifies two different origins. This gives necessity of
the palette criterion and a separate failure of pure symmetry. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {B : Diagram P} {p : Level P}

def against (i j : Ink) := if j = i then blank else red

theorem two_outvote {T : Type} [DecidableEq T] (g : Ink → T) (i : Ink) :
    majority (fun j => g (against i j)) = g red := by
  cases i <;> simp [majority,against]
  all_goals split <;> first | rfl | assumption | exact Eq.symm (by assumption)

/-- This uses equality on actual compatible markings, even when
there are none. -/
theorem collapse (f : Map (request p) (branches p)) (e : ballot B p = wires f) :
    wires (B:=B) (pickBranch p blank) = wires (pickBranch p red) := by
  funext d
  let i : Ink := (f.read p (asked p)).val
  let r := relabel p (against i)
  let g := through r d
  have k := congrArg (fun u : Transfer B (branches p) (request p) =>
    (u g).read p (asked p)) e
  change (ballot B p g).read p (asked p) = g.read p (f.read p (asked p)) at k
  rw [cast_vote] at k
  have vote : marks g = fun c => marks d (against i c) := by
    funext c
    exact congrArg (d.read p) (relabel_p p _ c)
  have read : g.read p (f.read p (asked p)) = marks d blank := by
    have a : against i i = blank := by simp [against]
    exact congrArg (fun z => d.read p (branch p p z)) a
  rw [vote,two_outvote,read] at k
  exact (via (X:=branches p) (p:=p) (branch p p blank) d).trans
    ((congrArg (deliver (p:=p) (B:=B)) k.symm).trans
      (via (X:=branches p) (p:=p) (branch p p red) d).symm)

theorem different (p : Level P) : pickBranch p blank ≠ pickBranch p red := by
  intro eq
  have t := congrArg (fun f : Map (request p) (branches p) => f.read p (asked p)) eq
  change (pickBranch p blank).read p (asked p) = (pickBranch p red).read p (asked p) at t
  rw [picked,picked] at t
  have e := congrArg (fun i : (labelsAt p p).val => i.val) t
  change (branch p p blank).val = (branch p p red).val at e
  rw [branch_here,branch_here] at e
  contradiction

theorem no_ballot (good : Codense B) (f : Map (request p) (branches p)) :
    ballot B p ≠ wires f := by
  intro e
  obtain ⟨_,_,u⟩ := good _ (stable (pickBranch p blank))
  exact different p ((u _ rfl).symm.trans (u _ (collapse f e)))

theorem requires (good : Codense B) : Rich B := by
  intro q
  by_cases t : Nonempty (Triple B q)
  · exact t
  obtain ⟨f,h,_⟩ := good _ (blind t)
  exact False.elim (no_ballot good f h)

theorem criterion (B : Diagram P) : Codense B ↔ Rich B :=
  ⟨requires,fun h => recover (furnish h)⟩

theorem group_insufficient (good : Codense B) (p : Level P) :
    (∀ r : Map B B, Function.Injective (r.read p) → Commutes (ballot B p) r) ∧
    ¬ ∃ f, ballot B p = wires f :=
  ⟨fun _ h => reversible _ h, fun ⟨f,h⟩ => no_ballot good f h⟩

end Catena.Marks
