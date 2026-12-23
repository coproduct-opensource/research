import MarkInstallation

/-! A transfer can be an involution on markings, preserve every
valuation, agree with the identity whenever two labels coincide,
and still have no input-independent origin map. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink Dye Catena.Universal.Views

def groupOfThree : Site := ⟨ternary,done,fun _ => ()⟩
abbrev group := layered groupOfThree

def permute : Ink → Ink
  | blank => blank
  | red => blue
  | blue => red

def twist : Map group group := lift (A:=groupOfThree) (B:=groupOfThree)
  ⟨permute,id,fun _ => rfl⟩

theorem reverse_twist (p : Level layers) (x : Row group p) :
    twist.read p (twist.read p x) = x := by
  cases p <;> cases x <;> rfl

abbrev Drawing := Map group card

def separate (d : Drawing) : Prop :=
  d.read true blank ≠ d.read true red ∧ d.read true blank ≠ d.read true blue ∧
    d.read true red ≠ d.read true blue

instance (d : Drawing) : Decidable (separate d) := by unfold separate; infer_instance

def switch : Transfer card group group :=
  fun d => if separate d then through twist d else d

theorem self_inverse (d : Drawing) : switch (switch d) = d := by
  by_cases k : separate d
  · have w : separate (through twist d) := ⟨k.2.1,k.1,Ne.symm k.2.2⟩
    rw [switch,switch,ite_eq_left k,ite_eq_left w]
    exact same fun p x => congrArg (d.read p) (reverse_twist p x)
  · simp [switch,k]

theorem balanced (p : Level layers) : Conserves switch p := by
  intro d v
  unfold switch
  split
  · have inj : Function.Injective (twist.read p) := by
      intro x y e
      exact (reverse_twist p x).symm.trans ((congrArg (twist.read p) e).trans (reverse_twist p y))
    have onto : Function.Surjective (twist.read p) := fun x => ⟨_,reverse_twist p x⟩
    exact Nat.le_antisymm
      (injected (A:=group.cells p) (B:=group.cells p) _ inj (fun x => v (d.read p x)))
      (covered (A:=group.cells p) (B:=group.cells p) _ onto (fun x => v (d.read p x)))
  · rfl

theorem renamable (r : Op) (h : Function.Injective (own r)) : Commutes switch r := by
  intro d
  have k : separate (through d r) ↔ separate d := by
    have iffNe (x y) : own r x ≠ own r y ↔ x ≠ y := ⟨fun e f => e (congrArg _ f),fun e k => e (h k)⟩
    exact and_congr (iffNe _ _) (and_congr (iffNe _ _) (iffNe _ _))
  by_cases e : separate d
  · rw [switch,ite_eq_left (k.mpr e),switch,ite_eq_left e]; rfl
  · rw [switch,ite_eq_right (fun t => e (k.mp t)),switch,ite_eq_right e]

def allThree : Drawing := lift (A:=groupOfThree) (B:=five)
  ⟨hidden,fun _ => blank,by intro x;cases x <;> rfl⟩

theorem detects_switch : ¬ Commutes switch merge := by
  intro k
  have eq := congrArg (fun d : Drawing => d.read true red) (k allThree)
  exact absurd eq (by decide : b ≠ a)

theorem switch_responds : Responsive switch := by
  intro p
  constructor
  · intro y z ne
    obtain ⟨d,h⟩ := (three_suffice.1 group p).1 y z ne
    refine ⟨switch d,?_⟩
    rw [self_inverse]
    exact h
  · intro x
    let d := singled (X:=group) (shades p) x
    let e := clear (shades p) group
    refine ⟨d,e,x,fun _ n => other (shades p) n,?_⟩
    have left : switch d = d := by
      cases p with
      | false => cases x; rfl
      | true => cases x <;> rfl
    have right : switch e = e := by
      cases p <;> rfl
    rw [left,right]
    exact active (shades p) x

theorem same_histograms :
    (∀ d, switch (switch d) = d) ∧ (∀ p, Conserves switch p) ∧
      Responsive switch ∧ (∀ r, Function.Injective (own r) → Commutes switch r) ∧
      (∀ d, ¬ separate d → switch d = d) ∧
      ¬ Commutes switch merge ∧ ∀ f, switch ≠ wires f :=
  ⟨self_inverse,balanced,switch_responds,renamable,fun _ h => ite_eq_right h,
    detects_switch,fun f e => detects_switch (by rw [e]; exact stable f merge)⟩

end Catena.Marks
