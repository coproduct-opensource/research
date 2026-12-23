import ControlBoard

/-! Certified alternatives with and without a separate demand
    for interpretation coherence. The order is additional contacts. -/
namespace Catena.Federation

def jointDesk (truth : Bool) : Settings :=
  { base with approval := true, joint := true, translate := truth }

def direct (c t u : Bool) : Settings :=
  ⟨c,!c,true,true,true,t,!t,u,!u,false⟩

def menus (truth : Bool) : List Settings :=
  jointDesk truth :: [false,true].flatMap fun c =>
    (if truth then [true] else [false,true]).flatMap fun t =>
      [false,true].map fun u => direct c t u

def Works (truth : Bool) (s : Settings) := Exact s ∧ (truth = true → Consistent s)

def satisfies (truth : Bool) (s : Settings) := blueprint s && (!truth || s.translate)

theorem criterion (truth : Bool) (s : Settings) :
    satisfies truth s = true ↔ Works truth s := by
  rw [satisfies,Bool.and_eq_true,← (synthesis s).1,Works,meaning]
  cases truth <;> simp

def reduce (truth : Bool) (s : Settings) :=
  if s.joint then jointDesk truth else direct s.cloud s.translate s.upstream

variable {s : Settings} {truth : Bool}

theorem selected (h : Works truth s) : reduce truth s ∈ menus truth := by
  unfold reduce
  split <;> unfold menus
  · exact List.mem_cons_self
  · have c (b : Bool) : b ∈ [false,true] := by cases b <;> decide
    have t : s.translate ∈ (if truth then [true] else [false,true]) := by
      split
      · rename_i e
        rw [(meaning _).mp (h.2 e)]
        exact .head _
      · exact c _
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s.cloud,c _,
      List.mem_flatMap.mpr ⟨s.translate,t,List.mem_map.mpr ⟨s.upstream,c _,rfl⟩⟩⟩)

theorem trimmed (h : Works truth s) : included (reduce truth s) s = true := by
  have b := (synthesis s).1.mp h.1
  have w := (Bool.and_eq_true_iff.mp b).1
  apply subset.mpr
  intro i
  unfold reduce
  split
  · rename_i j
    cases i <;> simp [jointDesk,base,has,w,j]
    exact fun e => (meaning _).mp (h.2 e)
  · rename_i j
    have n := (Bool.and_eq_true_iff.mp b).2
    simp [j] at n
    obtain ⟨⟨⟨⟨a,p⟩,k⟩,t⟩,u⟩ := n
    cases i <;> simp [direct,has,w,a,p]
    · exact (either_bit _ _).mpr k
    · exact (either_bit _ _).mpr t
    · exact (either_bit _ _).mpr u

theorem choices (truth : Bool) :
    (menus truth).Nodup ∧ (menus truth).length = (if truth then 5 else 9) ∧
    ∀ s ∈ menus truth, satisfies truth s = true := by cases truth <;> decide

set_option maxRecDepth 4096 in
theorem incomparable (truth : Bool) :
    ∀ a ∈ menus truth, ∀ b ∈ menus truth, included a b = true → a = b := by
  cases truth <;> decide

theorem frontier (truth : Bool) (s : Settings) :
    s ∈ menus truth ↔
      Works truth s ∧ ∀ r, Works truth r → included r s = true → r = s := by
  constructor
  · intro m
    refine ⟨(criterion _ _).mp ((choices truth).2.2 s m),?_⟩
    intro r w k
    have e := incomparable truth _ (selected w) s m (sub_trans (trimmed w) k)
    exact sub_same k (e ▸ trimmed w)
  · rintro ⟨h,least⟩
    have m := selected h
    exact (least _ ((criterion _ _).mp ((choices truth).2.2 _ m)) (trimmed h)) ▸ m

theorem no_least (truth : Bool) :
    ¬∃ s, Works truth s ∧ ∀ r, Works truth r → included s r = true := by
  rintro ⟨s,w,h⟩
  have e (r) (m : r ∈ menus truth) : s = r :=
    let k := (frontier truth r).mp m
    k.2 s w (h r k.1)
  have y := (e (jointDesk truth) (by cases truth <;> decide)).symm.trans
    (e (direct true true true) (by cases truth <;> decide))
  exact Bool.noConfusion (congrArg Settings.joint y)

theorem fees :
    (work (jointDesk false),rounds (jointDesk false)) = (10,7) ∧
    (work (jointDesk true),rounds (jointDesk true)) = (13,7) ∧
    ∀ c t u : Bool, work (direct c t u) = 20 ∧
      rounds (direct c t u) = if c then 5 else 4 := by decide

end Catena.Federation
