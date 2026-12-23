import MarkThreshold

/-! Build a linear extension, removing duplicate listings.
A level precedes all strictly coarser levels. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {p q : Level P} {xs : List (Level P)}

def Ahead (x y : Level P) := ¬ P.sees x y

def arrange (p : Level P) : List (Level P) → List (Level P)
  | [] => [p]
  | x::ys => if P.sees x p then
      if x = p then x::ys else p::x::ys
    else x::arrange p ys

theorem placed (p q : Level P) (xs : List (Level P)) :
    q ∈ arrange p xs ↔ q = p ∨ q ∈ xs := by
  induction xs with
  | nil => simp [arrange]
  | cons x ys ih =>
    rw [arrange]
    split
    · split
      · subst x; simp
      · simp
    · simp [ih,or_left_comm]

theorem arranged (p : Level P) (h : xs.Pairwise Ahead) :
    (arrange p xs).Pairwise Ahead := by
  induction xs with
  | nil => simp [arrange]
  | cons x ys ih =>
    have a := List.pairwise_cons.mp h
    rw [arrange]
    split
    · rename_i xp
      split
      · exact h
      · rename_i ne
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro y hy v
        rcases List.mem_cons.mp hy with rfl | m
        · exact ne (P.antisymm xp v)
        · exact a.1 y m (P.chain xp v)
    · rename_i v
      refine List.pairwise_cons.mpr ⟨?_,ih a.2⟩
      intro y hy
      rcases (placed _ _ _).mp hy with rfl | m
      · exact v
      · exact a.1 y m

def sequence : List (Level P) → List (Level P)
  | [] => []
  | x :: xs => arrange x (sequence xs)

theorem sequenced (xs : List (Level P)) :
    (sequence xs).Pairwise Ahead ∧ ∀ q, q ∈ sequence xs ↔ q ∈ xs := by
  induction xs with
  | nil => simp [sequence]
  | cons x ys ih =>
    exact ⟨arranged x ih.1, fun q => by rw [sequence,placed,ih.2,List.mem_cons]⟩

def below (q : Level P) :=
  (sequence P.points.values).filter fun p => decide (P.sees p q)

theorem lower (p q : Level P) : p ∈ below q ↔ P.sees p q := by
  simp [below,(sequenced _).2,P.points.member]

theorem order (q : Level P) : (below q).Pairwise Ahead :=
  List.Pairwise.filter _ (sequenced _).1

theorem once (q : Level P) : (below q).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.imp _ (order q)
  intro x y h eq
  subst y
  exact h (P.self x)

end Catena.Marks
