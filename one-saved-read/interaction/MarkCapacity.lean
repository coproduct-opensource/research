import MarkEnvelope

/-! The largest number of output positions which can pass a suite
is attained simultaneously at all levels. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B X Y : Diagram P} {R : Tests B}
variable {p : Level P} {F : Transfer B X Y}

theorem differs {T U : Type} [DecidableEq U] (s : Scan T)
    (v w : T → U) (ne : v ≠ w) : ∃ d, v d ≠ w d := by
  cases t : s.list.any (fun d => decide (v d ≠ w d)) with
  | true =>
    obtain ⟨d,_,k⟩ := List.any_eq_true.mp t
    exact ⟨d,of_decide_eq_true k⟩
  | false =>
    apply False.elim
    apply ne
    funext d
    by_cases h : v d = w d
    · exact h
    · exact False.elim (Bool.noConfusion (t.symm.trans
        (List.any_eq_true.mpr ⟨d,s.contains d,decide_eq_true h⟩)))

theorem answers_differ (R : Tests B) (X : Diagram P) (p : Level P) :
    Distinguishes (sample R X) p := by
  intro v w ne
  exact differs (maps X B) v.val w.val (fun eq => ne (Subtype.ext eq))

def includeRow (R : Tests B) (X : Diagram P) : Map X (envelope R X) :=
  factor (F:=wires (skip X)) (R:=R) (fun _ _ => stable _ _)

theorem retained (cal : Calibrated B) (R : Tests B) (X : Diagram P) :
    Responsive (sample R X) := by
  intro i
  refine ⟨answers_differ _ _ _,?_⟩
  intro x
  obtain ⟨d,e,y,k,n⟩ := (cal X i).2 x
  exact ⟨d,e,(includeRow R X).read i y,k,n⟩

theorem embedded (t : Pass R F) (ok : Distinguishes F p) :
    Function.Injective ((factor t).read p) := by
  intro i j eq
  by_cases e : i = j
  · exact e
  obtain ⟨d,ne⟩ := ok _ _ e
  exact False.elim (ne (congrArg ((sample R X d).read p) eq))

theorem embeddable (R : Tests B) (cal : Calibrated B) (X : Diagram P) (p : Level P) :
    Function.Injective ((includeRow R X).read p) :=
  embedded (F:=wires (skip X)) _ (cal X p).1

theorem splitList (g : Map X Y) (p : Level P) (h : Function.Injective (g.read p)) :
    ((rows (X.cells p)).map (g.read p)).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.map _ _ (List.nodup_iff_pairwise_ne.mp (cleaned _))
  exact fun _ _ uneq eq => uneq (h eq)

theorem capacity (t : Pass R F) (ok : Distinguishes F p) :
    units Y p ≤ units (envelope R X) p := by
  have l := splitList (factor t) p (embedded t ok)
  have k := length_bound (r:=rows ((envelope R X).cells p)) l (fun {_} _ => listed _ _)
  rw [List.length_map] at k
  exact k

theorem tight (g : Map X Y) (inj : Function.Injective (g.read p))
    (small : units Y p ≤ units X p) : Function.Surjective (g.read p) := by
  intro y
  let l := (rows (X.cells p)).map (g.read p)
  by_cases e : y ∈ l
  · obtain ⟨x,_,eq⟩ := List.mem_map.mp e
    exact ⟨x,eq⟩
  · have more := List.nodup_cons.mpr ⟨e,splitList g p inj⟩
    have v := length_bound (r:=rows (Y.cells p)) more (fun {_} _ => listed _ _)
    rw [List.length_cons,List.length_map] at v
    exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans v small))

end Catena.Marks
