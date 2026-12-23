import TableStart

/-! Three local edits after a reset. Each has one input and one
    output operand. Updating a report with no private preimage
    requires a negative test. A refinement never changes a report. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


def group (p : Move A B) (x : A.owner.val) (y : B.owner.val) : Move A B where
  owner i := if A.report i = A.report x then y else p.owner i
  guest u := if u = A.report x then B.report y else p.guest u
  preserves i := by split <;> first | rfl | exact p.preserves i

def vacant (p : Move A B) (u : A.guest.val) (b : B.guest.val)
    (h : first A u = none) : Move A B where
  owner := p.owner
  guest v := if v = u then b else p.guest v
  preserves i := by rw [ite_eq_right ((absent A u).mp h i)]; exact p.preserves i

def detail (p : Move A B) (x : A.owner.val) (y : B.owner.val)
    (h : B.report y = p.guest (A.report x)) : Move A B where
  owner i := if i = x then y else p.owner i
  guest := p.guest
  preserves i := by
    split
    · subst i; exact h
    · exact p.preserves i

inductive Edit (A B : Site) where
  | group (x : A.owner.val) (y : B.owner.val)
  | vacant (u : A.guest.val) (b : B.guest.val)
  | detail (x : A.owner.val) (y : B.owner.val)

def step (p : Move A B) : Edit A B → Option (Move A B)
  | .group x y => some (group p x y)
  | .vacant u b => if h : first A u = none then some (vacant p u b h) else none
  | .detail x y =>
      if h : B.report y = p.guest (A.report x) then some (detail p x y h) else none

def run (p : Move A B) : List (Edit A B) → Option (Move A B)
  | [] => some p
  | e :: es => (step p e).bind fun q => run q es

theorem append (p : Move A B) (es fs : List (Edit A B)) :
    run p (es ++ fs) = (run p es).bind fun q => run q fs := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,run,run]
    cases step p e with
    | none => rfl
    | some q => exact ih q

end Catena.Instructions
