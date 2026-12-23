import MarkFive

/-! All eight singleton tests are short words in the three operations.
The third power of the first operation swaps the two public colours. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Dye Ink

def twice := through spin spin
def thrice := through twice spin
def reverseCycle := through twice twice
def one := through merge (through thrice merge)
def last := through merge (through thrice (through exchange exchange))

def secretWord : Dye → Op
  | b => one
  | a => through twice one
  | c => through reverseCycle one
  | d => through exchange (through twice one)
  | e => through thrice (through exchange (through twice one))

def publicWord : Ink → Op
  | blue => last
  | red => through thrice last
  | blank => through exchange (through thrice last)

theorem secret_code (k : Dye) :
    paint (shades true) (tint k) = secretWord k := by
  apply same
  intro i z
  cases k <;> cases i <;> cases z <;> rfl

theorem public_code (k : Ink) :
    paint (shades false) (tint k) = publicWord k := by
  apply same
  intro i z
  cases k <;> cases i <;> cases z <;> rfl

theorem kit_law {X Y : Diagram layers} (F : Transfer card X Y) :
    Pass kit F ↔ Uniform F := by
  refine ⟨?_,fun t r _ => t r⟩
  intro h
  have s := h spin (.head _)
  have e := h exchange (.tail _ (.head _))
  have m := h merge (.tail _ (.tail _ (.head _)))
  have u : Commutes F twice := chain s s
  have v : Commutes F thrice := chain u s
  have w : Commutes F one := chain m (chain v m)
  have z : Commutes F last := chain m (chain v (chain e e))
  apply (enough shades F).mp
  intro p k
  cases p with
  | true =>
    have a := chain u w
    apply (congrArg (Commutes F) (secret_code k)).mpr
    cases k
    · exact a
    · exact w
    · exact chain (chain u u) w
    · exact chain e a
    · exact chain v (chain e a)
  | false =>
    apply (congrArg (Commutes F) (public_code k)).mpr
    cases k
    · exact chain e (chain v z)
    · exact chain v z
    · exact z

theorem three_suffice : Sufficient kit :=
  (test_character kit).mpr fun _ k => recover shades _ ((kit_law _).mp k)

end Catena.Marks
