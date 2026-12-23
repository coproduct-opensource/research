import MarkTwo

/-! An optimal two-view palette and five operations on its labels.
The first three are reversible. The exchange of a public and a
confidential group loses detail. The last operation merges reports. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Catena.Universal.Views Ink

inductive Dye where
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

open Dye

def shown : Ink → Dye
  | blank => a
  | red => d
  | blue => e

def hidden : Ink → Dye
  | blank => a
  | red => b
  | blue => c

def report : Dye → Ink
  | d => red
  | e => blue
  | _ => blank

def five : Site :=
  ⟨⟨Dye,[a,b,c,d,e],by intro x; cases x <;> simp, inferInstance⟩,ternary,report⟩

abbrev card := layered five
abbrev Op := Map card card

def shades : Basis card
  | false => publicSet five shown (by
      intro i j eq
      cases i <;> cases j <;> first | rfl | contradiction)
  | true => privateSet five hidden
      (by intro i j eq; cases i <;> cases j <;> first | rfl | contradiction)
      (by intro i j; cases i <;> cases j <;> rfl)

def op (f : Dye → Dye) (g : Ink → Ink)
    (ok : ∀ x, report (f x) = g (report x)) : Op :=
  lift (A:=five) (B:=five) ⟨f,g,ok⟩

def flip : Op :=
  op (fun x => match x with | a => b | b => a | i => i) id (by intro x; cases x <;> rfl)
def turn : Op :=
  op (fun x => match x with | b => c | c => b | i => i) id (by intro x; cases x <;> rfl)
def swap : Op :=
  op (fun x => match x with | d => e | e => d | i => i)
    (fun i => match i with | red => blue | blue => red | blank => blank)
    (by intro x; cases x <;> rfl)

def exchange : Op :=
  op (fun x => match x with | d => a | e => e | _ => d)
    (fun i => match i with | red => blank | blue => blue | blank => red)
    (by intro x; cases x <;> rfl)

def merge : Op :=
  op (fun x => match x with | c => a | d => a | i => i)
    (fun i => match i with | blue => blue | _ => blank)
    (by intro x; cases x <;> rfl)

def spin := through flip (through turn swap)

def kit : Tests card := [spin,exchange,merge]

def Reversible (t : Op) := ∃ r : Op, through t r = skip card ∧ through r t = skip card

theorem undo : Reversible spin := by
  refine ⟨through swap (through turn flip),?_,?_⟩
  all_goals apply same; intro p x; cases p <;> cases x <;> rfl

theorem least : (units card true = 5 ∧ units card false = 3) ∧
    (singletonTests shades).length = 8 := by decide

end Catena.Marks
