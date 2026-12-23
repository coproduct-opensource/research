import MarkQuestions

/-! Each free bit says whether to take the base answer or the
first different one. A recoding either collapses both labels or
leaves the entire equality pattern with the base intact. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {A : Catalogue} {T : Type} [DecidableEq T]

def binaryRange (a : A.val) (f : A.val → T) :=
  ∀ i j, f i ≠ f a → f j ≠ f a → f i = f j

def alternative (a : A.val) (f : A.val → T) (k : (A.val → Bool) → Bool) :=
  let u := apart (A:=A) a f
  if k u then f ((A.values.find? u).getD a) else f a

theorem respected (a : A.val) (f : A.val → T) (k : (A.val → Bool) → Bool) (r : T → T)
    (ok : binaryRange (A:=A) a f) :
    alternative a (fun i => r (f i)) k = r (alternative a f k) := by
  let g := fun i => r (f i)
  let v := apart (A:=A) a g
  let u := apart (A:=A) a f
  cases h : A.values.find? v with
  | none =>
    have all (i) : r (f i) = r (f a) := by
      by_cases q : r (f i) = r (f a)
      · exact q
      · exact False.elim (List.find?_eq_none.mp h i (A.member i) (decide_eq_true q))
    change (if k v then _ else _) = _
    simp only [alternative,show v = apart a (fun i => r (f i)) from rfl,all]
    split <;> split <;> first | rfl | exact (all _).symm | exact all _
  | some j =>
    have good : v j = true := List.find?_some h
    have miss : r (f j) ≠ r (f a) := of_decide_eq_true good
    have diff : f j ≠ f a := fun e => miss (congrArg r e)
    have eq : v = u := by
      funext i
      have p : r (f i) ≠ r (f a) ↔ f i ≠ f a := by
        refine ⟨fun n e => n (congrArg r e),?_⟩
        intro e
        rw [ok _ j e diff]
        exact miss
      simp only [v,u,apart,g,p]
    change (if k v then r (f ((A.values.find? v).getD a)) else r (f a)) = _
    rw [eq]
    change _ = r (if k u then f ((A.values.find? u).getD a) else f a)
    split <;> rfl

theorem selected_signal (a : A.val) (k : (A.val → Bool) → Bool)
    (s : Bool → T) (u : Function.Injective s)
    (f : A.val → Bool) (e : f a = false) (active : f ≠ off _) :
    alternative (A:=A) a (fun i => s (f i)) k = s (k f) := by
  have eq : apart (A:=A) a (fun i => s (f i)) = f := by
    funext i
    simp only [apart,e]
    cases f i with
    | false => simp
    | true => exact decide_eq_true fun h => Bool.noConfusion (u h)
  unfold alternative
  simp only [eq,e]
  cases h : A.values.find? f with
  | none =>
    have t : f = off _ := funext fun i =>
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp h i (A.member i))
    exact False.elim (active t)
  | some i =>
    have v : f i = true := List.find?_some h
    cases k f <;> simp [v]

open Ink
variable {P : Levels} {B X Y : Diagram P} {p : Level P}

def TwoValued (B X : Diagram P) (p : Level P) (x : Row X p) :=
  ∀ d : Map X B, binaryRange (A:=X.cells p) x (d.read p)

def freeBit {x : Row X p} (h : TwoValued B X p x)
    (k : (Row X p → Bool) → Bool) : Verdict B X p :=
  ⟨fun d => alternative (A:=X.cells p) x (d.read p) k,
    fun r _ d => respected x (d.read p) k (r.read p) (h d)⟩

theorem with_signal (x : Row X p) (h : TwoValued B X p x) (t : Double B p)
    (k : (Row X p → Bool) → Bool) (f : Row X p → Bool)
    (e : f x = false) (active : f ≠ off _) :
    (freeBit h k).val (markBits t f) = signal t (k f) := by
  change alternative (A:=X.cells p) x ((markBits (X:=X) t f).read p) k = _
  rw [show (markBits (X:=X) t f).read p = fun i => signal t (f i) from
    funext (signal_here _ _)]
  exact selected_signal x k _ (sees_signal t) f e active

theorem reaches (x : Row X p) (h : TwoValued B X p x) (t : Double B p)
    {l : List (Row X p)} (e : rows (X.cells p) = x :: l) :
    units (envelope (allTests B) X) p = ceiling (units X p) := by
  letI : DecidableEq (Row X p → Bool) := decideSame (scan (X.cells p))
  have n : (x::l).Nodup := e ▸ cleaned (X.cells p).values
  have d := List.nodup_cons.mp n
  let s := powers (nonzero l)
  have nd : s.Nodup :=
    unique_flags (List.nodup_cons.mp (unique_flags d.2)).2
  have inject : (s.map (freeBit h)).Nodup := by
    apply mapped _ nd
    intro i m j r eq
    funext f
    by_cases w : f ∈ nonzero l
    · obtain ⟨active,a⟩ := (nonzero_iff d.2).mp w
      have b := a x d.1
      apply sees_signal t
      rw [← with_signal x h t i f b active,eq,with_signal _ h t j f b active]
    · exact (not_set m f w).trans (not_set r f w).symm
  apply Nat.le_antisymm (upper t X)
  have w := map_count (k:=rows ((envelope (allTests B) X).cells p))
    inject (fun {_} _ => listed _ _)
  unfold units
  rw [e,List.length_cons,ceiling,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  unfold s at w
  rw [power_count,nonzero_count] at w
  exact w

end Catena.Marks
