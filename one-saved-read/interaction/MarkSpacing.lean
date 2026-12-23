import MarkOrder

/-! Adding a level that distinguishes three previously indistinguishable
sections leaves room for at least two new rows. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B : Diagram P}
variable {i j p q : Level P} {xs : List (Level P)}

def Echo (xs : List (Level P)) (x y : Row B q) :=
  ∀ p ∈ xs, ∀ h : P.sees p q, B.cut h x = B.cut h y

instance decEcho (xs : List (Level P)) (x y : Row B q) : Decidable (Echo xs x y) :=
  let pred := fun p => if h : P.sees p q then decide (B.cut h x = B.cut h y) else true
  if u : xs.all pred then
    .isTrue fun p m h => of_decide_eq_true (by
      have t := List.all_eq_true.mp u p m
      simpa only [pred,dite_eq_left h] using t)
  else .isFalse (fun t => u (List.all_eq_true.mpr fun p m => by
    unfold pred
    split
    · exact decide_eq_true (t _ m _)
    · rfl))

theorem echo_self (xs : List (Level P)) (x : Row B q) : Echo xs x x :=
  fun _ _ _ => rfl

theorem echo_tail {x y : Row B q} (k : Echo (p::xs) x y) : Echo xs x y :=
  fun t m => k t (.tail _ m)

def Distinct (xs : List (Level P)) (l : List (Row B q)) :=
  l.Pairwise fun x y => ¬ Echo xs x y

theorem single {l : List (Row B q)} (sep : Distinct xs l)
    {x y : Row B q} (a : x ∈ l) (b : y ∈ l) (e : Echo xs x y) : x = y := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp a with rfl | u <;> rcases List.mem_cons.mp b with rfl | v
    · rfl
    · exact False.elim (head _ v e)
    · exact False.elim (head _ u (fun i j k => (e i j k).symm))
    · exact ih tail u v

def clashes (xs : List (Level P)) (l : List (Row B q)) (x : Row B q) :=
  l.any fun y => decide (Echo xs x y)

theorem clash {l : List (Row B q)} {x : Row B q} :
    clashes xs l x = true ↔ ∃ y ∈ l, Echo xs x y := by
  simp [clashes]

theorem extra {l : List (Row B q)} {x : Row B q} (sep : Distinct xs l)
    (free : clashes xs l x = false) : Distinct xs (x::l) := by
  refine List.pairwise_cons.mpr ⟨fun z m e => ?_,sep⟩
  exact Bool.noConfusion (free.symm.trans (clash.mpr ⟨z,m,e⟩))

theorem advance (t : Triple B p) (seen : P.sees p q)
    (new : ∀ j ∈ xs, ¬ P.sees p j) (l : List (Row B q)) (sep : Distinct xs l)
    (a b : Ink)
    (u : clashes (p::xs) l ((t.arms a).val q) = true)
    (v : clashes (p::xs) l ((t.arms b).val q) = true) : a = b := by
  obtain ⟨x,hx,e⟩ := clash.mp u
  obtain ⟨y,hy,f⟩ := clash.mp v
  have sameRow : x = y := by
    apply single sep hx hy
    intro j m h
    exact ((echo_tail e j m h).symm.trans ((t.arms a).restrict h)).trans
      ((t.shared _ (new _ m) a b).trans
      (((t.arms b).restrict h).symm.trans (echo_tail f j m h)))
  apply t.separate
  exact ((t.arms a).restrict seen).symm.trans ((e _ (.head _) seen).trans
    ((congrArg (B.cut seen) sameRow).trans (((f _ (.head _) seen).symm.trans
      ((t.arms b).restrict seen)))))

open Ink

theorem two_free (k : Ink → Bool) (h : ∀ a b, k a = true → k b = true → a = b) :
    ∃ a b, a ≠ b ∧ k a = false ∧ k b = false := by
  have ok (a b : Ink) (d : a ≠ b) (hit : k a = true) : k b = false := by
    cases e : k b with
    | true => exact False.elim (d (h _ _ hit e))
    | false => rfl
  cases e : k blank with
  | true => exact ⟨red,blue,by decide,ok _ _ (by decide) e,ok _ _ (by decide) e⟩
  | false =>
    cases r : k red with
    | true => exact ⟨blank,blue,by decide,e,ok _ _ (by decide) r⟩
    | false => exact ⟨blank,red,by decide,e,r⟩

end Catena.Marks
