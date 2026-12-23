import TableReports

/-! Two passes. After the public pass all private refinements are
    legal. This is a list of instructions computed from finite data.
    Its length includes duplicates in each input catalogue. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


def exactEdit (f : Move A B) (i : A.owner.val) : Edit A B := .detail i (f.owner i)

theorem finish (p f : Move A B) (e : p.guest = f.guest) (is : List A.owner.val) :
    ∃ q, run p (is.map (exactEdit f)) = some q ∧
      q.guest = f.guest ∧ (∀ i ∈ is, q.owner i = f.owner i) ∧
      ∀ i, i ∉ is → q.owner i = p.owner i := by
  induction is generalizing p with
  | nil => exact ⟨p,rfl,e,fun _ h => False.elim (List.not_mem_nil h),fun _ _ => rfl⟩
  | cons i is ih =>
    have good : B.report (f.owner i) = p.guest (A.report i) := by rw [e,f.preserves]
    let b := detail p i (f.owner i) good
    have ok : step p (exactEdit f i) = some b := dite_eq_left good
    obtain ⟨q,w,r,g,k⟩ := ih b e
    refine ⟨q,?_,r,?_,?_⟩
    · rw [List.map_cons,run,ok,Option.bind_some]; exact w
    · intro j hj
      by_cases t : j ∈ is
      · exact g j t
      · have a := (List.mem_cons.mp hj).resolve_right t
        subst j
        rw [k _ t]
        exact ite_eq_left rfl
    · intro j hj
      have ne : j ≠ i := fun t => hj (List.mem_cons.mpr (.inl t))
      have miss : j ∉ is := fun t => hj (List.mem_cons.mpr (.inr t))
      rw [k _ miss]
      exact ite_eq_right ne

def compile (f : Move A B) : List (Edit A B) :=
  A.guest.values.map (publicEdit f) ++ A.owner.values.map (exactEdit f)

theorem size (f : Move A B) :
    (compile f).length = A.guest.values.length + A.owner.values.length := by
  rw [compile,List.length_append,List.length_map,List.length_map]

theorem overwrite (p f : Move A B) : run p (compile f) = some f := by
  obtain ⟨b,s,t⟩ := reports p f
  obtain ⟨q,w,r,g,_⟩ := finish b f t A.owner.values
  have eq : q = f := Views.ext (fun i => g i (A.owner.member i)) (congrFun r)
  rw [compile,append,s,Option.bind_some,w,eq]

theorem executes (f : Move A B) : run (reset (ready f)) (compile f) = some f :=
  overwrite _ _

theorem normal_form (p f g : Move A B) :
    run p (compile f) = run p (compile g) ↔
    compile f = compile g := by
  rw [overwrite,overwrite]
  refine ⟨fun e => congrArg compile (Option.some.inj e),fun e => ?_⟩
  exact (overwrite p f).symm.trans ((congrArg (run p) e).trans (overwrite p g))

end Catena.Instructions
