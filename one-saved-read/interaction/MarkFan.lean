import MarkAlternatives

/-! Inputs which always report the same value outside the cone
above p. A missing triple forces every simultaneous painting to use
at most two values at p, for every number of inputs. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {B X Y : Diagram P} {p : Level P}
variable {A : Catalogue}

def foldTo (p : Level P) (z : A.val) (i j : Level P) (x : A.val) :=
  if P.sees p j ∧ ¬ P.sees p i then z else x

def fan (p : Level P) (z : A.val) : Diagram P where
  cells _ := A
  cut := fun {i j} _ => foldTo p z i j
  stay := by simp [foldTo]
  iter := by
    intro i j k h r x
    by_cases v : P.sees p i
    · simp [foldTo,v,P.chain v h]
    by_cases u : P.sees p j
    · simp [foldTo,u,P.chain u r,v]
    simp [foldTo,u,v]

def spoke (p : Level P) (z x : A.val) (i : Level P) := if P.sees p i then x else z

def track {z : A.val} (d : Map (fan (A:=A) p z) B) (x : A.val) :
    Section B where
  val i := d.read i (spoke p z x i)
  restrict := by
    intro i j h
    rw [d.agree]
    apply congrArg (d.read i)
    change foldTo p z i j _ = _
    by_cases e : P.sees p i
    · simp [spoke,foldTo,e,P.chain e h]
    by_cases w : P.sees p j <;> simp [spoke,foldTo,e,w]

theorem bottleneck (poor : ¬ Nonempty (Triple B p)) (z : A.val) (i : A.val) :
    TwoValued B (fan (A:=A) p z) p i := by
  intro d x y u v
  by_cases e : d.read p x = d.read p y
  · exact e
  apply False.elim
  apply poor
  let g : Ink → A.val
    | blank => i
    | red => x
    | blue => y
  have one : Function.Injective (fun c => d.read p (g c)) := by
    intro a b
    cases a <;> cases b <;> simp [g,u,v,e,Ne.symm u,Ne.symm v,Ne.symm e]
  refine ⟨⟨fun c => track d (g c),?_,?_⟩⟩
  · intro a b k
    apply one
    simpa [track,spoke,P.self] using k
  · intro q t a b
    simp [track,spoke,t]

theorem hit (cal : Calibrated B) (poor : ¬ Nonempty (Triple B p)) (z : A.val) :
    units (envelope (allTests B) (fan (A:=A) p z)) p = ceiling (rows A).length := by
  obtain ⟨t⟩ := pairOf cal p
  cases e : rows A with
  | nil => exact False.elim (List.not_mem_nil (e ▸ listed A z))
  | cons i l =>
    rw [← e]
    exact reaches i (bottleneck poor z i) t e

end Catena.Marks
