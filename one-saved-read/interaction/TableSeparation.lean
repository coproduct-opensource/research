import TableWitness

/-! The cost law holds in all four services. They admit the same
    one-probe pilot and can all install the demand book between
    plain names. Each refuses some lossless transfers between named
    interfaces. Even changing the output alphabet cannot fix that. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions.Models

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {k : Key}


open Audit.Geometry

def quick (k : Key) (a : Audit.Batch 2) : Saving (service k) a where
  desk := Audit.compile (Audit.indexed 2)
  lawful := Audit.authorized a (Audit.index_form 2)
  less := by
    have r := Audit.attain (Audit.index_form 2) (0,true)
    exact ⟨0,_,_,r,by rw [Audit.tape,Audit.yes]; exact Nat.lt_succ_self 1⟩
  file := plain (file (Audit.indexed 2))
  ledger := ⟨id,fun i e => Bool.noConfusion (congrArg Prod.snd e),fun _ _ => Iff.rfl⟩
  slot := 0

theorem small (k : Key) (a : Audit.Batch 2) :
    Match (service k) (quick k a) :=
  filters k _ _

theorem book_runs (k : Key) {n : Nat} (a : Audit.Batch n) (c : Audit.Terms n)
    (s : Audit.Plan n) :
    Can (service k) (plain (publicInput s)) (plain (tickets (questions n))) (book a c s) :=
  ⟨⟨_,open_source _ _ _⟩,rfl⟩

def Handles (k : Key) :=
  ∀ {n : Nat} (a : Audit.Batch n) (b r : Nat),
    (∃ d, Audit.Correct a d ∧ Audit.Channels d b ∧ Audit.Bounded d r ∧
      ∃ Y : (frameFor k).Obj, Nonempty (Ledger d ((service k).form Y).val)) ↔ n ≤ b*r

theorem prices (k : Key) : Handles k := by
  intro n a b r
  constructor
  · rintro ⟨d,h,l,t,_⟩
    exact (Audit.boundary a b r).mp ⟨d,h,l,t⟩
  · intro h
    obtain ⟨f,i,p⟩ := Audit.realize_capacity a h
    exact ⟨_,f,i,p,plain (file (Audit.byName (Audit.block h))),
      ⟨⟨id,fun j e => Bool.noConfusion (congrArg Prod.snd e),fun _ _ => Iff.rfl⟩⟩⟩

theorem independent (k : Key) (a : Audit.Batch 2) :
    (service k).Detects ∧ (service k).Covers ∧
    (∀ i, Allows (service k) i ↔ k ≠ i) ∧
    Match (service k) (quick k a) ∧ Handles k ∧
    (∀ B (p : Arrow k (marked joined) (plain B)), ¬ Monic (C:=model) p.val) ∧
    ¬ (service k).Programs ∧ ¬ Nonempty (Machine (service k)) ∧
    ¬ Nonempty (Truth (frameFor k)) ∧ ¬ Elementary (frameFor k) :=
  ⟨observes k,offers k,deleted k,small k a,prices k,
    fun _ => impossible exampleData,
    fun t => not_total k ((local_iff _).mp ((basis _).mpr t)),
    no_adapter k,no_classifier exampleData k,no_semantics k⟩

end Catena.Instructions.Models
