import MarkCounts

/-! A converse starting with an unweighted security requirement.
If the test permits faithfully returning the inputs and never permits
a net increase, every commuting transfer must already have a unique
geometric origin, including transfers that fail the resource checks. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {X Y B : Diagram P}

def NoMint (B : Diagram P) :=
  ∀ {X Y : Diagram P} (F : Transfer B X Y), Uniform F → Responsive F →
    ∀ p, units Y p ≤ units X p

theorem conservation (a : Basis B) {F : Transfer B X Y} (h : Uniform F)
    (ok : Responsive F) (p : Level P) :
    Conserves F p ∧ units Y p = units X p := by
  have strong := (accounting a F h p).2.2.mp (ok p)
  have e := strong (paint (a p) fun _ => .blank) (fun _ => 1)
  exact ⟨strong,(unit_price _ p).symm.trans (e.trans (unit_price _ p))⟩

theorem mint (cal : Calibrated B) (p : Level P) (poor : ¬ Nonempty (Triple B p)) :
    Uniform (fourth B p) ∧ Responsive (fourth B p) ∧
    units (branches p) p = 3 ∧ units (enlarged p) p = 4 :=
  ⟨fun _ => also_four (blind poor _),convincing cal p,three_units p,four_units p⟩

theorem safety (B : Diagram P) : Calibrated B ∧ NoMint B ↔ Codense B := by
  constructor
  · rintro ⟨cal,ok⟩
    apply (criterion _).mpr
    intro p
    by_cases h : Nonempty (Triple B p)
    · exact h
    obtain ⟨comm,res,three,four⟩ := mint cal p h
    have e := ok _ comm res p
    rw [three,four] at e
    exact absurd e (by decide)
  · intro h
    let a := furnish (requires h)
    exact ⟨calibrated a, fun _ u r p => Nat.le_of_eq (conservation a u r p).2⟩

/-- At an arbitrary level of every calibrated palette the faulty transfer
commutes with every reversible relabelling. Even a larger alphabet cannot
repair a test restricted to symmetries. -/
theorem symmetries (cal : Calibrated B) (p : Level P) :
    (∀ r : Map B B, Function.Injective (r.read p) → Commutes (fourth B p) r) ∧
    Responsive (fourth B p) ∧ units (branches p) p = 3 ∧ units (enlarged p) p = 4 :=
  ⟨fun r inj => also_four (reversible r inj),convincing cal p,three_units p,four_units p⟩

theorem sharp_safety (P : Levels) :
    (Calibrated (palette P) ∧ NoMint (palette P)) ∧
    (∀ p, ((palette P).cells p).values.length = minimum p) ∧
    ∀ (B : Diagram P), Calibrated B → NoMint B →
      ∀ p, ∃ labels : List (Row B p), labels.length = minimum p ∧ labels.Nodup :=
  ⟨(safety _).mpr (recover dyes),size,fun _ c s => cost ((safety _).mp ⟨c,s⟩)⟩

end Catena.Marks
