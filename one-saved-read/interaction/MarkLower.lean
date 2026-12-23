import MarkSpacing

/-! A pointwise lower bound on the number of distinct marks.
No linear order, nonempty top context or surjective restriction maps
are assumed. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B : Diagram P}
variable {p q : Level P} {xs : List (Level P)}

theorem add_two (t : Triple B p) (seen : P.sees p q)
    (new : ∀ j ∈ xs, ¬ P.sees p j) (l : List (Row B q)) (sep : Distinct xs l) :
    ∃ a b, Distinct (p::xs) (a::b::l) := by
  let k := fun c => clashes (p::xs) l ((t.arms c).val q)
  obtain ⟨a,b,ne,wa,wb⟩ := two_free k (advance t seen new l sep)
  have extended : Distinct (p::xs) l :=
    List.Pairwise.imp (fun h v => h (echo_tail v)) sep
  refine ⟨(t.arms a).val q,(t.arms b).val q, List.pairwise_cons.mpr ⟨?_,extra extended wb⟩⟩
  intro y mem clashY
  rcases List.mem_cons.mp mem with rfl | m
  · exact ne (t.separate (((t.arms a).restrict seen).symm.trans
      ((clashY _ (.head _) seen).trans ((t.arms b).restrict seen))))
  · exact Bool.noConfusion (wa.symm.trans (clash.mpr ⟨y,m,clashY⟩))

theorem many (rich : Rich B) (q : Level P) (ord : xs.Pairwise Ahead)
    (vis : ∀ i ∈ xs, P.sees i q) :
    ∃ l : List (Row B q), l.length = 1 + 2 * xs.length ∧ Distinct xs l := by
  induction xs with
  | nil =>
    obtain ⟨t⟩ := rich q
    exact ⟨[(t.arms .blank).val q],rfl,by simp [Distinct]⟩
  | cons p xs ih =>
    obtain ⟨t⟩ := rich p
    obtain ⟨new,next⟩ := List.pairwise_cons.mp ord
    obtain ⟨l,s,u⟩ := ih next fun i m => vis _ (.tail _ m)
    obtain ⟨a,b,v⟩ := add_two t (vis p (.head _)) new l u
    exact ⟨a::b::l,by simp only [List.length_cons,s,Nat.mul_succ,Nat.add_assoc],v⟩

def minimum (q : Level P) := 1 + 2 * (below q).length

theorem cost (law : Codense B) (q : Level P) :
    ∃ l : List (Row B q), l.length = minimum q ∧ l.Nodup := by
  obtain ⟨l,s,v⟩ := many (requires law) q (order q) (fun i => (lower i q).mp)
  refine ⟨l,s,List.nodup_iff_pairwise_ne.mpr ?_⟩
  apply List.Pairwise.imp _ v
  intro x y h eq
  subst y
  exact h (echo_self _ _)

theorem length_bound {A : Type} {l r : List A} (d : l.Nodup) (s : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (s (.head _))
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d
    have rest : xs ⊆ a ++ b := by
      intro y m
      apply List.mem_append.mpr
      rcases List.mem_append.mp (s (.tail _ m)) with h | h
      · exact .inl h
      rcases List.mem_cons.mp h with rfl | t
      · exact False.elim (fresh m)
      · exact .inr t
    simpa only [List.length_append,List.length_cons,Nat.add_assoc] using
      Nat.add_le_add_right (ih nd rest) 1

theorem lower_bound (law : Codense B) (q : Level P) :
    minimum q ≤ (B.cells q).values.length := by
  obtain ⟨_,s,v⟩ := cost law q
  rw [← s]
  exact length_bound v fun {_} _ => (B.cells q).member _

end Catena.Marks
