import RecordTasks

/-! A public report may outlive its owner. Use its actual fiber
    for possible demand and unanimous permission, including the
    empty fiber. All tests are executable over finite tables. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

variable {A B X : Site}

def may (A : Site) (P : A.owner.val → Bool) (z : A.guest.val) :=
  A.owner.values.any fun x => decide (A.report x = z) && P x

def must (A : Site) (P : A.owner.val → Bool) (z : A.guest.val) :=
  !(may A (fun x => !(P x)) z)

theorem may_iff {P : A.owner.val → Bool} {z : A.guest.val} :
    may A P z = true ↔ ∃ x, A.report x = z ∧ P x = true := by
  simp only [may,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨x,_,t⟩ => ⟨x,t⟩,fun ⟨x,t⟩ => ⟨x,A.owner.member x,t⟩⟩

theorem must_iff {P : A.owner.val → Bool} {z : A.guest.val} :
    must A P z = true ↔ ∀ x, A.report x = z → P x = true := by
  unfold must
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,may_iff]
  constructor
  · intro k x e
    cases q : P x with
    | false => exact (k ⟨x,e,by rw [q];rfl⟩).elim
    | true => rfl
  · rintro h ⟨x,e,t⟩
    rw [h x e] at t
    contradiction

theorem adjoints (P : A.owner.val → Bool) (D : A.guest.val → Bool) :
    ((∀ z, may A P z = true → D z = true) ↔
      ∀ x, P x = true → D (A.report x) = true) ∧
    ((∀ x, D (A.report x) = true → P x = true) ↔
      ∀ z, D z = true → must A P z = true) := by
  refine ⟨⟨fun h x k => h _ (may_iff.mpr ⟨x,rfl,k⟩),?_⟩,⟨?_,?_⟩⟩
  · intro h z e
    obtain ⟨x,rfl,k⟩ := may_iff.mp e
    exact h x k
  · intro h z k
    exact must_iff.mpr fun x e => h x (e.symm ▸ k)
  · intro h x e
    exact must_iff.mp (h _ e) x rfl

def Lifts (f : Move X A) := ∀ x a, A.report a = f.guest x →
  ∃ y, X.report y = x ∧ f.owner y = a

def ExactFor (f : Move X A) (P : A.owner.val → Bool) :=
  ∀ z, may X (fun x => P (f.owner x)) z = may A P (f.guest z)

/-- The sharp condition for a single correlated test. A successful
    joint witness suffices, even if some other input was dropped. -/
theorem per_test (f : Move X A) (P : A.owner.val → Bool) :
    ExactFor f P ↔ ∀ z a, A.report a = f.guest z → P a = true →
      ∃ y, X.report y = z ∧ P (f.owner y) = true := by
  constructor
  · intro h z a e k
    have t := (may_iff (A:=A) (P:=P) (z:=f.guest z)).mpr ⟨a,e,k⟩
    rw [← h z] at t
    exact may_iff.mp t
  · intro h z
    apply Bool.eq_iff_iff.mpr
    rw [may_iff,may_iff]
    constructor
    · rintro ⟨y,rfl,c⟩
      exact ⟨f.owner y,f.preserves y,c⟩
    · rintro ⟨a,e,k⟩
      exact h z a e k

theorem exact_square (f : Move X A) :
    Lifts f ↔ ∀ P, ExactFor f P := by
  constructor
  · intro l P
    apply (per_test _ _).mpr
    intro z a e h
    obtain ⟨y,k,rfl⟩ := l z a e
    exact ⟨y,k,h⟩
  · intro h z a e
    obtain ⟨y,k,t⟩ := (per_test _ _).mp (h (fun v => decide (v = a))) z a e
      (decide_eq_true rfl)
    exact ⟨y,k,of_decide_eq_true t⟩

theorem unanimous_square (f : Move X A) :
    Lifts f ↔ ∀ (P : A.owner.val → Bool) z,
      must X (fun x => P (f.owner x)) z = must A P (f.guest z) := by
  rw [exact_square]
  constructor
  · intro h P z
    exact congrArg Bool.not (h (fun x => !(P x)) z)
  · intro h P z
    simpa only [must,Bool.not_not] using congrArg Bool.not (h (fun a => !(P a)) z)

theorem compose_square {f : Move X A} {g : Move A B} (k : Lifts f) (t : Lifts g) :
    Lifts (model.comp f g) := by
  intro x b e
  obtain ⟨a,r,h⟩ := t (f.guest x) b e
  obtain ⟨y,m,u⟩ := k x a r
  exact ⟨y,m,(congrArg g.owner u).trans h⟩

end Catena.Audit.Geometry
