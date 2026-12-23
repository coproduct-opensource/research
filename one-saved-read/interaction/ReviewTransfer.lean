import ReviewPermission

/-! Transfer is exact when all private records compatible with each
    local report can be recovered. Surjectivity at both views and
    preservation of every marginal question can still miss a join. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

variable {n : Nat} {X A : Site}

def Reuses (f : Move X A) (p : A.owner.val → Fin n → Bool) :=
  ∀ z i, (issueTest X (fun x => p (f.owner x))).guest z i =
    (issueTest A p).guest (f.guest z) i

theorem pull_ticket (f : Move X A) (p : A.owner.val → Fin n → Bool) :
    Reuses f p ↔ ∀ i, ExactFor f (fun a => p a i) :=
  ⟨fun e i z => e z i,fun e z i => e i z⟩

theorem every_ticket (f : Move X A) :
    Lifts f ↔ ∀ k, ∀ p : A.owner.val → Fin k → Bool, Reuses f p := by
  rw [exact_square]
  exact ⟨fun h _ p => (pull_ticket _ _).mpr (fun _ => h _),
    fun h p => (pull_ticket _ _).mp (h 1 (fun a _ => p a)) 0⟩

theorem use_again {s : Plan n} (c : Terms n) (a : Batch n) (f : Move X (file s))
    (h : Lifts f) :
    Reuses f (failed a) ∧ ∀ xs, Reuses f (veto c xs) :=
  ⟨(every_ticket f).mp h _ _,fun _ => (every_ticket f).mp h _ _⟩

def joint : Site := ⟨Finite.both (Finite.slots 2) Finite.bit,Finite.done,fun _ => ()⟩
def divided : Site := ⟨joint.owner,Finite.bit,fun x : Input 2 => if x.1 = 0 then x.2 else !x.2⟩
def collapse : Move divided joint := ⟨id,fun _ => (),fun _ => rfl⟩

theorem survives :
    Function.Surjective collapse.owner ∧ Function.Surjective collapse.guest :=
  ⟨fun x => ⟨x,rfl⟩,fun _ => ⟨true,rfl⟩⟩

theorem by_slot (p : Fin 2 → Bool) : ExactFor collapse (fun x => p x.1) := by
  apply (per_test _ _).mpr
  intro z a _ h
  let i : Fin 2 := a.1
  let b : Bool := z
  by_cases m : i = 0
  · exact ⟨(i,b),show (if i = 0 then b else !b) = b from ite_eq_left m,h⟩
  · exact ⟨(i,!b),show (if i = 0 then !b else !!b) = b by simp [m],h⟩

theorem by_status (p : Bool → Bool) : ExactFor collapse (fun x => p x.2) := by
  apply (per_test _ _).mpr
  intro z a _ h
  have eqOr : ∀ x y : Bool, x = y ∨ (!x) = y := by decide
  rcases eqOr a.2 z with e|e
  · exact ⟨((0 : Fin 2),a.2),e,h⟩
  · exact ⟨((1 : Fin 2),a.2),e,h⟩

theorem lost_pair :
    (issueTest divided (failed (plain 2))).guest true (0 : Fin 2) = false ∧
    (issueTest joint (failed (plain 2))).guest () (0 : Fin 2) = true ∧
    (must divided (fun w => bit w 0) true = true) ∧
    (must joint (fun w => bit w 0) () = false) := by
  decide

theorem no_transfer :
    ¬ Reuses collapse (failed (plain 2)) ∧ ¬ Lifts collapse := by
  have m : ¬ Reuses collapse (failed (plain 2)) := by
    intro h
    exact Bool.noConfusion (lost_pair.1.symm.trans ((h true (0 : Fin 2)).trans lost_pair.2.1))
  exact ⟨m,fun h => m ((every_ticket _).mp h _ _)⟩

def afterZero := { tied with
  grant := fun w i => w.2 || decide (w.1 = 1) || decide (i = 0) }

attribute [local instance] allowedDec

theorem prefix_matters :
    aFirst ∈ candidates afterZero ∧ bFirst ∉ candidates afterZero ∧
    (forbid afterZero aFirst []).guest (0 : Fin 2) (1 : Fin 2) = true ∧
    (forbid afterZero aFirst [0]).guest (0 : Fin 2) (1 : Fin 2) = false := by
  have y : Allowed afterZero aFirst := by decide
  have t : ¬ Allowed afterZero bFirst := by decide
  refine ⟨List.mem_filter.mpr ⟨searched y.1,decide_eq_true y⟩,
    fun m => t (of_decide_eq_true (List.mem_filter.mp m).2),?_⟩
  decide

end Catena.Audit.Geometry
