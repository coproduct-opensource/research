import MarkBits

/-! Anchor one input and ask which others differ from it. Each
nonempty subset of the remaining inputs contributes at most one bit
to the answer. A test must commute even with irreversible recodings. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {B X Y : Diagram P} {p : Level P}

abbrev Verdict (B X : Diagram P) (p : Level P) := Answer (allTests B) X p

variable {A : Catalogue} {T : Type} [DecidableEq T]

def apart (a : A.val) (f : A.val → T) := fun x => decide (f x ≠ f a)

def readBit (t : Double B p) (v : Verdict B X p) (f : Row X p → Bool) : Bool :=
  decide (v.val (markBits t f) ≠ signal t false)

theorem experiment (t : Double B p) (v : Verdict B X p) (d : Map X B)
    (f : Row B p → Bool) :
    readBit t v (fun x => f (d.read p x)) = f (v.val d) := by
  have a := v.property (markBits t f) ((maps _ _).contains _) d
  rw [observed,signal_here] at a
  unfold readBit
  rw [a]
  cases f (v.val d) with
  | false => simp
  | true => exact decide_eq_true (fun h => Bool.noConfusion (sees_signal t h))

theorem empty_bit (t : Double B p) (v : Verdict B X p) : readBit t v (off _) = false :=
  experiment t v (markBits (X:=X) t (off _)) (off _)

theorem visible_bit (t : Double B p) (v : Verdict B X p) (f : Row X p → Bool) :
    v.val (markBits t f) = signal t (readBit t v f) := by
  let r (z : Row B p) := decide (z ≠ signal t false)
  let d := markBits (X:=X) t f
  have eq : (fun x => r (d.read p x)) = f := by
    funext x
    unfold d r
    rw [signal_here]
    cases f x with
    | false => simp
    | true => exact decide_eq_true (fun h => Bool.noConfusion (sees_signal t h))
  have e := v.property (markBits t r) ((maps _ _).contains _) d
  rw [observed,signal_here,eq] at e
  exact e

def encodeBits (a : Row X p) (t : Double B p) (v : Verdict B X p)
    (f : Row X p → Bool) : Bool := if f a then false else readBit t v f

theorem result_bit (a : Row X p) (t : Double B p) (v : Verdict B X p) (d : Map X B)
    (r : Row B p → Bool) (e : r (d.read p a) = false) :
    encodeBits a t v (fun x => r (d.read p x)) = r (v.val d) := by
  simp [encodeBits,e,experiment]

theorem injectBits (a : Row X p) (t : Double B p) :
    Function.Injective (encodeBits (X:=X) a t) := by
  intro f g h
  apply Subtype.ext
  funext d
  suffices same : ∀ r : Row B p → Bool, r (d.read p a) = false → r (f.val d) = r (g.val d) by
    by_cases eq : f.val d = d.read p a
    · have k := same (fun z => decide (z ≠ d.read p a)) (by simp)
      simp [eq] at k
      exact eq.trans k.symm
    · have k := same (fun z => decide (z = f.val d)) (by simp [Ne.symm eq])
      simp at k
      exact k.symm
  intro r k
  rw [← result_bit a t f d r k,← result_bit a t g d r k,h]

theorem codes (a : Row X p) {l : List (Row X p)} (e : rows (X.cells p) = a :: l)
    (t : Double B p) (v : Verdict B X p) [DecidableEq (Row X p → Bool)] :
    encodeBits a t v ∈ powers (nonzero l) := by
  apply all_flags
  intro f n
  by_cases h : f a = true
  · simp [encodeBits,h]
  have zero : f = off _ := by
    by_cases z : f = off _
    · exact z
    have d : (a :: l).Nodup := e ▸ cleaned (X.cells p).values
    apply False.elim
    apply n
    apply (nonzero_iff (List.nodup_cons.mp d).2).mpr
    refine ⟨z,?_⟩
    intro y k
    have m : y ∈ a :: l := e ▸ listed (X.cells p) y
    rw [(List.mem_cons.mp m).resolve_right k]
    exact Bool.eq_false_iff.mpr h
  rw [encodeBits,ite_eq_right h,zero,empty_bit]

def ceiling (n : Nat) := if n = 0 then 0 else 2^(2^(n-1)-1)

theorem no_answers (t : Double B p) (e : rows (X.cells p) = []) :
    ∀ _ : Verdict B X p, False := by
  intro v
  have q : (fun _ : Row X p => true) = off _ := by
    funext x
    exact False.elim (List.not_mem_nil (e ▸ listed (X.cells p) x))
  have h := experiment t v (markBits (X:=X) t (off _)) (fun _ => true)
  rw [q, empty_bit] at h
  exact Bool.noConfusion h

omit [DecidableEq T] in
theorem map_count {U : Type} {l : List T} {k : List U} {f : T → U}
    (d : (l.map f).Nodup) (e : l.map f ⊆ k) : l.length ≤ k.length := by
  exact Nat.le_trans (Nat.le_of_eq (List.length_map (as:=l) (f:=f)).symm) (length_bound d e)

theorem upper (t : Double B p) (X : Diagram P) :
    units (envelope (allTests B) X) p ≤ ceiling (units X p) := by
  let E := envelope (allTests B) X
  change (rows (E.cells p)).length ≤ ceiling (rows (X.cells p)).length
  cases e : rows (X.cells p) with
  | nil =>
    have h : rows (E.cells p) = [] := by
      cases rows (E.cells p) with
      | nil => rfl
      | cons x _ => exact False.elim (no_answers t e x)
    rw [h]; exact Nat.zero_le _
  | cons a l =>
    letI : DecidableEq (Row X p → Bool) := decideSame (scan (X.cells p))
    let f := encodeBits (X:=X) a t
    have d : ((rows (E.cells p)).map f).Nodup :=
      mapped f (cleaned (E.cells p).values) fun _ _ _ _ eq => injectBits (X:=X) a t eq
    have w := map_count (k:=powers (nonzero l)) d (by
      intro z m
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact codes a e t v)
    rw [power_count,nonzero_count] at w
    rw [ceiling,List.length_cons,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    exact w

end Catena.Marks
