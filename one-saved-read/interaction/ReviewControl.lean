import ReviewCases

/-! Two changes in the information contract. A post hoc certificate can
    pick the failing row before it reads anything. A verdict oracle
    can skip all probes. Neither is a desk. -/
namespace Catena.Audit

def clairvoyant (w : Input 2) : Tape 2 :=
  if w.2 then [0,1] else [w.1]

def postHoc (w : Input 2) (xs : Tape 2) (b : Bool) := xs = clairvoyant w ∧ b = w.2

theorem fits_rush (a : Batch 2) (w : Input 2) :
    (∃ xs y, postHoc w xs y) ∧
    ∀ xs y, postHoc w xs y → Covers rush w xs ∧ (y = true ↔ Good a w) := by
  refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨⟨?_,fun _ _ => rfl⟩,(good_iff a w).symm⟩
  rcases w with ⟨p,b⟩
  cases b <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem after_the_fact {w v : Input 2} {xs : Tape 2} {b : Bool}
    (h : postHoc w xs b) (e : Agree w v xs) : postHoc v xs b := by
  obtain ⟨rfl,rfl⟩ := h
  rcases w with ⟨p,x⟩
  rcases v with ⟨q,y⟩
  cases x
  · have t := e p List.mem_cons_self
    simp [bit] at t
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨rfl,rfl⟩
  · have either : q ∈ clairvoyant (p,true) := by
      have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases h q with rfl|rfl
      · exact List.mem_cons_self
      · exact .tail _ (.head _)
    have t := e q either
    simp [bit] at t
    subst y
    exact ⟨rfl,rfl⟩

theorem cannot_resume :
    postHoc (0,true) [0,1] true ∧ Agree (0,true) (1,false) ([] : Tape 2) ∧
    ¬ ∃ zs b, postHoc (1,false) (0 :: zs) b := by
  refine ⟨⟨rfl,rfl⟩,fun _ k => (List.not_mem_nil k).elim,?_⟩
  rintro ⟨_,_,f,_⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (List.cons.inj f).1

/-- Allow the handle to depend on the verdict. -/
theorem shortcut (a : Batch 2) :
    (∀ w : Input 2, walk (bit w) (.endWith w.2) = ([],w.2) ∧
      (w.2 = true ↔ Good a w)) ∧
    ¬ ∃ d, Correct a d ∧ Channels d 2 ∧ Bounded d 0 := by
  rw [boundary]
  exact ⟨fun w => ⟨rfl,(good_iff _ _).symm⟩,by decide⟩

theorem finite_boundary (a : Batch 10) :
    (∃ d, Correct a d ∧ Channels d 3 ∧ Bounded d 4) ∧
    ¬ ∃ d, Correct a d ∧ Channels d 3 ∧ Bounded d 3 := by
  rw [boundary,boundary]
  decide

end Catena.Audit
