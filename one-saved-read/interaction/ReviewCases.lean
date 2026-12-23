import ReviewScale

/-! Two slots distinguish privacy, grants, the cost of refusal and
    a budget for actually executing more than one plan. -/
namespace Catena.Audit

def pair (opaqueHandle : Bool) (onRefusal : Fin 2 → Nat) : Terms 2 where
  price := regular 2
  limit w := invoice (if w.2 then 2 else onRefusal w.1)
  grant _ _ := true
  privatePair _ _ k := opaqueHandle && decide (k = .dispatch)

def free := pair false (fun _ => 2)
def tied := pair true (fun _ => 2)
def early := pair true (fun i => if i = 0 then 1 else 2)
def rush := pair true (fun _ => 1)
def concealed := { free with
  privatePair := fun w v k => decide (k = Reader.review) && !w.2 && !v.2 }
def withheld := { tied with grant := fun w i => decide (w.1 = i) }

def aFirst : Plan 2 := fun _ => [0,1]
def bFirst : Plan 2 := fun _ => [1,0]

theorem alternatives :
    (candidates free).length = 3 ∧ (candidates tied).length = 2 ∧
    (candidates early).length = 1 ∧ (candidates rush).isEmpty = true ∧
    (candidates concealed).isEmpty = true ∧ (candidates withheld).isEmpty = true := by
  decide

attribute [local instance] allowedDec

theorem one_best (a : Batch 2) : Greatest a early (compile aFirst) := by
  have k : Allowed early aFirst := by decide
  have m : aFirst ∈ candidates early := List.mem_filter.mpr ⟨searched k.1,decide_eq_true k⟩
  apply singleton a m
  obtain ⟨_,z⟩ := List.length_eq_one_iff.mp alternatives.2.2.1
  intro t y
  rw [z] at y m
  exact (List.eq_of_mem_singleton m).trans (List.eq_of_mem_singleton y).symm

theorem no_best (a : Batch 2) : (∃ d, Meets a tied d) ∧ ¬ ∃ d, Greatest a tied d := by
  have x : Allowed tied aFirst := by decide
  have y : Allowed tied bFirst := by decide
  have i : aFirst ∈ candidates tied := List.mem_filter.mpr ⟨searched x.1,decide_eq_true x⟩
  have j : bFirst ∈ candidates tied := List.mem_filter.mpr ⟨searched y.1,decide_eq_true y⟩
  refine ⟨⟨_,((admission a).mp i).2⟩,?_⟩
  intro h
  obtain ⟨_,_,k⟩ := (threshold a tied).mp h
  have e := congrFun ((k _ i).symm.trans (k _ j)) 0
  exact (by decide : aFirst 0 ≠ bFirst 0) e

theorem impossible (a : Batch 2) :
    (¬ ∃ d, Meets a rush d) ∧ (¬ ∃ d, Meets a concealed d) ∧
    (¬ ∃ d, Meets a withheld d) := by
  obtain ⟨_,_,_,x,y,z⟩ := alternatives
  rw [possible_exactly,possible_exactly,possible_exactly,x,y,z]
  decide

theorem no_double_spend :
    let one := pay tied.price (tape aFirst (0,true))
    let two := pay tied.price (tape bFirst (0,true))
    Within one (tied.limit (0,true)) ∧ Within two (tied.limit (0,true)) ∧
    one.work + two.work > (tied.limit (0,true)).work := by
  dsimp only
  unfold Within
  decide

end Catena.Audit
