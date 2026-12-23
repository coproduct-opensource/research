import Init

/-! Round trips for byte, flag and pair fields. -/
set_option backward.match.sparseCases false

namespace Catena.Tape

abbrev Bytes := List UInt8

structure Codec (A : Type) where
  push : A → Bytes → Bytes
  read : Bytes → Option (A × Bytes)
  round : ∀ a rest, read (push a rest) = some (a, rest)

variable {A B : Type}

def octet : Codec UInt8 where
  push := List.cons
  read
    | [] => none
    | a :: rest => some (a, rest)
  round _ _ := rfl

def flag : Codec Bool where
  push b rest := (if b then 1 else 0) :: rest
  read
    | 0 :: rest => some (false, rest)
    | 1 :: rest => some (true, rest)
    | _ => none
  round b _ := by cases b <;> rfl

def pair (a : Codec A) (b : Codec B) : Codec (A × B) where
  push v tail := a.push v.1 (b.push v.2 tail)
  read bytes := do
    let (x, rest) ← a.read bytes
    let (y, tail) ← b.read rest
    return ((x,y),tail)
  round := by
    intro v tail
    simp only [Codec.round, Option.bind_eq_bind, Option.bind_some, pure, Pure.pure]

theorem injective (c : Codec A) (x y : A) :
    c.push x [] = c.push y [] ↔ x = y := by
  constructor
  · intro h
    have e := congrArg c.read h
    rw [c.round, c.round] at e
    exact congrArg Prod.fst (Option.some.inj e)
  · exact fun e => e ▸ rfl

end Catena.Tape
