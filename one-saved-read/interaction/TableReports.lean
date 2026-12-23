import TableEdits

/-! Fill each public position once per enumeration entry. At an
    inhabited report one private representative gives a legal value
    for its whole group. The other private answers can wait. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


def publicEdit (f : Move A B) (u : A.guest.val) : Edit A B :=
  match first A u with
  | some x => .group x (f.owner x)
  | none => .vacant u (f.guest u)

theorem public_step (p f : Move A B) (u : A.guest.val) :
    ∃ q, step p (publicEdit f u) = some q ∧
      ∀ v, q.guest v = if v = u then f.guest u else p.guest v := by
  unfold publicEdit
  cases t : first A u with
  | none => exact ⟨_,dite_eq_left t,fun _ => rfl⟩
  | some x =>
    refine ⟨group p x (f.owner x),rfl,fun v => ?_⟩
    simp only [group,f.preserves,origin t]

theorem fill (p f : Move A B) (us : List A.guest.val) :
    ∃ q, run p (us.map (publicEdit f)) = some q ∧
      (∀ v ∈ us, q.guest v = f.guest v) ∧
      ∀ v, v ∉ us → q.guest v = p.guest v := by
  induction us generalizing p with
  | nil => exact ⟨p,rfl,fun _ h => False.elim (List.not_mem_nil h),fun _ _ => rfl⟩
  | cons u us ih =>
    obtain ⟨b,s,t⟩ := public_step p f u
    obtain ⟨q,w,g,k⟩ := ih b
    refine ⟨q,?_,?_,?_⟩
    · rw [List.map_cons,run,s,Option.bind_some]; exact w
    · intro v hv
      by_cases j : v ∈ us
      · exact g v j
      · have a := (List.mem_cons.mp hv).resolve_right j
        subst v
        rw [k _ j,t,ite_eq_left rfl]
    · intro v hv
      have ne : v ≠ u := fun e => hv (List.mem_cons.mpr (.inl e))
      have miss : v ∉ us := fun e => hv (List.mem_cons.mpr (.inr e))
      rw [k _ miss,t,ite_eq_right ne]

theorem reports (p f : Move A B) :
    ∃ q, run p (A.guest.values.map (publicEdit f)) = some q ∧ q.guest = f.guest := by
  obtain ⟨q,r,h,_⟩ := fill p f A.guest.values
  exact ⟨q,r,funext fun i => h i (A.guest.member i)⟩

end Catena.Instructions
