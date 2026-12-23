import MarkInstallation

/-! Frozen comparison. Specify a value for each equality pattern
using the repeated, odd and missing marks, or a position on ties.
The second implementation enumerates orbits instead. -/
set_option backward.match.sparseCases false
namespace Catena.Marks.Trial

open Catena.Universal.Finite

open Dye

abbrev Input := Dye × Dye × Dye
abbrev Rule := Input → Dye

def triple {α : Type} (xs : List α) :=
  xs.flatMap fun x => xs.flatMap fun y => xs.map fun z => (x,y,z)

def labels := [a,b,c,d,e]

def inputs := (triple labels).filter fun (x,y,z) =>
  report x == report y && report y == report z

def spare (x y : Dye) :=
  ([a,b,c].find? (fun z => z != x && z != y)).getD a

def choose (pos : Nat) (x y z : Dye) :=
  if pos = 0 then x else if pos = 1 then y else z

def rule (i j k m : Nat) : Rule := fun (x,y,z) =>
  if x = y ∧ y = z then x
  else if y = z then choose i y x (spare y x)
  else if x = z then choose j x y (spare x y)
  else if x = y then choose k x z (spare x z)
  else choose m x y z

def rules : List Rule :=
  (triple (List.range 3)).flatMap fun (i,j,k) =>
    (List.range 3).map (rule i j k)

def recode (r : Op) (t : Input) : Input :=
  (own r t.1, own r t.2.1, own r t.2.2)

def passes (f : Rule) (r : Op) : Bool :=
  inputs.all fun w => f (recode r w) == own r (f w)

def resolve (f : Rule) :=
  (List.range 3).filter fun i =>
    inputs.all fun (x,y,z) => f (x,y,z) == choose i x y z

def digit : Dye → Char
  | a => '0'
  | b => '1'
  | c => '2'
  | d => '3'
  | e => '4'

def row (ops : Tests card) (f : Rule) : String :=
  let answers := String.ofList (inputs.map fun t => digit (f t))
  let bits := String.ofList (ops.map fun r => if passes f r then '1' else '0')
  let origin := match resolve f with
    | [] => "-"
    | [n] => toString n
    | _ => "!"
  answers ++ " " ++ bits ++ " " ++ origin ++ "\n"

def key (f : Rule) := inputs.map fun t => (digit (f t)).toNat

def insert (f : Rule) : List Rule → List Rule
  | [] => [f]
  | g :: tail =>
    if (key f).lex (key g) (fun a b => decide (a < b)) then f :: g :: tail else g :: insert f tail

def render (ops : Tests card) := String.join ((rules.foldr insert []).map (row ops))

open Catena.Instructions Catena.Universal Catena.Universal.Views

def target : Formats.Local Formats.all := ⟨five,trivial⟩

def fromRows := @loadKit Formats.all (Formats.frame Formats.all)
  (Formats.literal Formats.all).toDisplay target
  (reference Formats.all) (Comparison.identity (C:=model) five)

def grid := (fromRows.map render).getD ""

theorem compiled (r : Tests card → String) (k : Option (Tests card)) (h : k = some kit) :
    (k.map r).getD "" = r kit := by rw [h]; rfl

theorem trial_equivalence : grid = render kit := by
  have h : fromRows = some kit := @loaded Formats.all (Formats.frame Formats.all)
    (Formats.literal Formats.all).toDisplay target
    (reference Formats.all) (Comparison.identity (C:=model) five)
  exact compiled render fromRows h

end Catena.Marks.Trial
