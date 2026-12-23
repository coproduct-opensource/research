import MarkSuite

/-! A branch may be chosen nondeterministically. Hold that branch
fixed when recolouring a step. Include held and retired units in the
measured diagrams. No rule here promises that a next step occurs. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B X Y Z : Diagram P}
variable {R : Tests B}

def nextRule (r : Rule X Y) (s : Rule Y Z) : Rule X Z :=
  fun p z x => ∃ y, s p z y ∧ r p y x

inductive Trace (R : Tests B) (X : Diagram P) :
    (Y : Diagram P) → Rule X Y → Transfer B X Y → Prop where
  | start : Trace R X X (fun _ y x => y = x) (wires (skip X))
  | step {Y Z : Diagram P} {r : Rule X Y} {s : Rule Y Z}
      {F : Transfer B X Y} {G : Transfer B Y Z} :
      Trace R X Y r F → Pass R G → Responsive G → Local G s →
      (∀ p y x, Decidable (s p y x)) →
      Trace R X Z (nextRule r s) (fun d => G (F d))

theorem joinedRule {r : Rule X Y} {s : Rule Y Z} {f : Map Y X} {g : Map Z Y}
    (h : Approved f r) (k : Approved g s) :
    Approved (through g f) (nextRule r s) :=
  fun p z => ⟨g.read p z,k _ _,h _ _⟩

theorem safe_prefix (ok : Sufficient R) {r : Rule X Y} {F : Transfer B X Y}
    (hist : Trace R X Y r F) :
    ∃ f : Map Y X, F = wires f ∧ Approved f r ∧
      (∀ g, F = wires g → f = g) ∧ ∀ p, Conserves F p ∧ units Y p = units X p := by
  let a := furnish (code ok)
  induction hist with
  | start =>
    exact ⟨skip X,rfl,fun _ _ => rfl,fun _ e => faithful a e,fun _ => ⟨fun _ _ => rfl,rfl⟩⟩
  | @step Y Z r s F G hist t tests adm dec ih =>
    obtain ⟨f,rfl,u,_,before⟩ := ih
    have after := conservation a ((simulate ok G).mp t) tests
    obtain ⟨g,rfl,_,_,only⟩ := readout ok t
    letI := dec
    have allowed := (only s).mp adm
    exact ⟨through g f,rfl,joinedRule u allowed,fun _ e => faithful a e,
      fun p => ⟨fun d v => ((after p).1 _ v).trans ((before p).1 d v),
        (after p).2.trans (before p).2⟩⟩

theorem sequential {F : Transfer B X Y} {G : Transfer B Y Z} (ok : Sufficient R)
    (t : Pass R F) (u : Pass R G) :
    Pass R (fun d => G (F d)) ∧
    ∀ (f : Map Y X) (g : Map Z Y), F = wires f → G = wires g →
      (fun d => G (F d)) = wires (through g f) := by
  obtain ⟨f,rfl,_⟩ := (test_character _).mp ok F t
  obtain ⟨g,rfl,_⟩ := (test_character _).mp ok G u
  refine ⟨fun r _ => stable (through g f) r,?_⟩
  intro i j hi hj
  rw [hi,hj]; rfl

end Catena.Marks
