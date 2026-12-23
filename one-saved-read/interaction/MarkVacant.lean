import MarkWidth
import MarkTwo

/-! Why calibration matters. Inject the three private marks into
four public reports, leaving one empty. This can prohibit every
increase and still reject legitimate identity transfers. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink Catena.Universal.Views

def vacancy : Catalogue :=
  ⟨Option Ink,[none,some blank,some red,some blue],by
    intro x
    cases x with
    | none => simp
    | some i => cases i <;> simp, inferInstance⟩

def narrow : Site := ⟨ternary,vacancy,some⟩
abbrev tags := layered narrow
def publicProbe : Triple tags false := publicSet narrow id (fun _ _ => Option.some.inj)

variable {X Y : Diagram layers}

def out (X : Diagram layers) (x : Row X true) : Row X false :=
  X.cut (p:=false) (q:=true) (fun _ => rfl) x

theorem recorded_tag (d : Map X tags) (x : Row X true) :
    some (d.read true x) = d.read false (out X x) :=
  d.agree (p:=false) (q:=true) (fun _ => rfl) x

def omitOne (x : Row X false) (miss : ∀ y, out X y ≠ x) : Map X tags where
  read := fun q => match (show Bool from q) with
    | true => fun _ => blank
    | false => fun i => if i = x then none else some blank
  agree := by
    intro i j h z
    cases i <;> cases j
    · rw [show X.cut h z = z from X.stay _ _]; rfl
    · change some blank = if out X z = x then none else some blank
      exact (ite_eq_right (miss z)).symm
    · exact False.elim (Bool.noConfusion (h rfl))
    · rfl

variable {F : Transfer tags X Y}

def publicSource (u : Uniform F) (x : Row Y false) :=
  localOrigin (t:=publicProbe) (F:=F) (fun _ => u _) x

theorem public_looks (u : Uniform F) (x : Row Y false) (d : Map X tags) :
    (F d).read false x = d.read false (publicSource u x) :=
  localRead (t:=publicProbe) (F:=F) (fun _ => u _) x d

def findSource (u : Uniform F) (x : Row Y true) :
    { y : Row X true // out X y = publicSource u (out Y x) } :=
  let b := publicSource u (out Y x)
  match h : (X.cells true).values.find? (fun y => decide (out X y = b)) with
  | some y => ⟨y,by
    have t := List.find?_some h
    exact of_decide_eq_true t⟩
  | none => False.elim (by
    have miss (y) : out X y ≠ b := fun e =>
      List.find?_eq_none.mp h y ((X.cells true).member y) (decide_eq_true e)
    let d := omitOne (X:=X) b miss
    have k := (recorded_tag (F d) x).trans (public_looks u _ _)
    have no : d.read false b = none := ite_eq_left rfl
    have wrong := k.trans no
    cases wrong)

theorem private_looks (u : Uniform F) (x : Row Y true) (d : Map X tags) :
    (F d).read true x = d.read true (findSource u x).val := by
  apply Option.some.inj
  rw [recorded_tag,public_looks u,recorded_tag,(findSource u x).property]

theorem no_credit (u : Uniform F) (k : Distinguishes F true) :
    units Y true ≤ units X true := by
  let f := fun y => (findSource u y).val
  have inj : Function.Injective f := by
    intro y z e
    by_cases h : y = z
    · exact h
    obtain ⟨d,w⟩ := k y z h
    apply False.elim
    apply w
    rw [private_looks u,private_looks u]
    exact congrArg (d.read true) e
  have d := mapped f (cleaned (Y.cells true).values) (fun _ _ _ _ h => inj h)
  exact map_count (k:=rows (X.cells true)) d (fun {_} _ => listed _ _)

theorem cannot_tell : ¬ Calibrated tags := by
  intro cal
  obtain ⟨t⟩ := pairOf cal true
  have h := invisible t.demo false (fun k => Bool.noConfusion (k rfl)) blank red
  exact t.distinct (Option.some.inj
    ((report_section (spectrum t.demo blank)).trans
      (h.trans (report_section (spectrum t.demo red)).symm)))

theorem without_calibration : NoMint tags ∧ ¬ Codense tags ∧
    (∀ (X : Diagram layers), Responsive (wires (B:=tags) (skip X)) →
      Function.Injective (out X)) := by
  refine ⟨?_,fun h => cannot_tell ((safety _).mpr h).1,?_⟩
  · intro X Y F h r p
    cases p with
    | false => exact no_growth publicProbe h (r _).1
    | true => exact no_credit h (r _).1
  · intro X ok x y e
    by_cases k : x = y
    · exact k
    obtain ⟨d,v⟩ := (ok true).1 x y k
    exact False.elim (v (Option.some.inj ((recorded_tag d x).trans
      ((congrArg (d.read false) e).trans (recorded_tag d y).symm))))

def byReport (X : Diagram layers) (f : Row X false → Ink) : Map X tags where
  read := fun q => match (show Bool from q) with
    | true => fun x => f (out X x)
    | false => fun i => some (f i)
  agree := by
    intro i j h z
    cases i <;> cases j
    · rw [show X.cut h z = z from X.stay _ _]; rfl
    · rfl
    · exact False.elim (Bool.noConfusion (h rfl))
    · rw [show X.cut h z = z from X.stay _ _]; rfl

theorem limited (X : Diagram layers) :
    Responsive (wires (B:=tags) (skip X)) ↔ Function.Injective (out X) := by
  refine ⟨without_calibration.2.2 X,?_⟩
  intro h p
  cases p with
  | false =>
    exact ⟨(no_copy (skip X) publicProbe).mpr (fun _ _ e => e),
      (no_loss (skip X) publicProbe).mpr (fun x => ⟨x,rfl⟩)⟩
  | true =>
    let d x := byReport X (dot (out X x))
    have head (x) : (d x).read true x = red := by
      change dot (out X x) (out X x) = red
      simp [dot]
    have tail (x y) (k : y ≠ x) : (d x).read true y = blank := by
      change dot (out X x) (out X y) = blank
      simp [dot,show out X y ≠ out X x from fun e => k (h e)]
    exact ⟨fun x y k => ⟨d x,fun e => Ink.noConfusion
        ((head x).symm.trans (e.trans (tail _ _ (Ne.symm k))))⟩,
      fun x => ⟨d x,byReport X (fun _ => blank),x,tail x,fun e =>
        absurd ((head x).symm.trans e) (by decide : red ≠ blank)⟩⟩

end Catena.Marks
