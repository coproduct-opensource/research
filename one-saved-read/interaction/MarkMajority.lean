import MarkBranches

/-! A majority with ties resolved by the first input respects every
injective recoding. If three labels are never distinguished together,
it respects every recoding at all. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {B : Diagram P} {p : Level P}
variable {T U : Type} [DecidableEq T] [DecidableEq U]

def majority (g : Ink → T) := if g red = g blue then g red else g blank

theorem renames (g : Ink → T) (r : T → U) (inj : Function.Injective r) :
    majority (fun i => r (g i)) = r (majority g) := by
  have eq : r (g red) = r (g blue) ↔ g red = g blue :=
    ⟨fun h => inj h,congrArg r⟩
  by_cases k : g red = g blue <;> simp [majority,eq,k]

theorem exposes (g : Ink → T) (r : T → U)
    (broken : majority (fun i => r (g i)) ≠ r (majority g)) :
    Function.Injective g := by
  have left : g blank ≠ g red := by
    intro e
    apply broken
    simp [majority,e]
  have right : g blank ≠ g blue := by
    intro e
    apply broken
    unfold majority
    simp only [e]
    split <;> split <;> first | rfl | assumption | exact congrArg r (Eq.symm (by assumption))
  have last : g red ≠ g blue := by
    intro e
    apply broken
    simp [majority,e]
  intro i j
  cases i <;> cases j <;> simp [left,right,last,Ne.symm left,Ne.symm right,Ne.symm last]

def marks (d : Map (branches p) B) (c : Ink) : Row B p := d.read p (branch p p c)

def ballot (B : Diagram P) (p : Level P) : Transfer B (branches p) (request p) :=
  fun d => deliver (p:=p) (majority (marks d))

theorem cast_vote (d : Map (branches p) B) :
    (ballot B p d).read p (asked p) = majority (marks d) :=
  delivered _

theorem reversible (r : Map B B) (inj : Function.Injective (r.read p)) :
    Commutes (ballot B p) r := by
  intro d
  unfold ballot
  rw [via]
  exact congrArg (deliver (B:=B) (p:=p)) (renames (marks d) (r.read p) inj)

theorem blind (h : ¬ Nonempty (Triple B p)) : Uniform (ballot B p) := by
  intro r d
  unfold ballot
  rw [via]
  apply congrArg (deliver (B:=B) (p:=p))
  by_cases b : majority (marks (through d r)) = r.read p (majority (marks d))
  · exact b
  exact False.elim (h ⟨⟨spectrum d,exposes (marks d) (r.read p) b,invisible d⟩⟩)

end Catena.Marks
