import ScopeSystem

/-! The complete implication starts with operational services.
    The same comparison that excludes blind reviews produces the
    pilot distinctions. The portable size bound applies only to
    emitted programs, never to the mathematical classification. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

open Universal Universal.Views
open Audit.Geometry

universe u v w
variable {C : Frame.{u,v}} {K : Formats.Kit} {m : Nat} {seed : Audit.Batch m}

structure Consequences (P : Formats.Presenter C K) : Prop where
  structureForced : Elementary C
  clientTasks : PortableJoins C ∧ Offline C
  equivalence : Nonempty (Comparison.Interpretation C model)
  notSets : ¬ Nonempty (Comparison.Interpretation C Finite.finite)
  allTables : ∀ A B, Installs P A B
  capacity : ∀ {n : Nat} (a : Audit.Batch n) (k b : Nat),
    (∃ d, Audit.Correct a d ∧ Audit.Channels d k ∧ Audit.Bounded d b) ↔ n ≤ k*b
  frontier : ∀ {n : Nat} (a : Audit.Batch n) (c : Audit.Terms n),
    Audit.Certified a c (Audit.solve c) ∧
    (∀ d, Audit.Meets a c d → ∃ p ∈ Audit.candidates c,
      Audit.Refines p d ∧ Audit.AtMost c.price (Audit.compile p) d) ∧
    (∀ p ∈ Audit.candidates c, Audit.Optimal a c (Audit.compile p)) ∧
    ∀ p ∈ Audit.candidates c, ∀ q ∈ Audit.candidates c,
      Audit.AtMost c.price (Audit.compile p) (Audit.compile q) → p = q
  executable : ∀ {n : Nat} (a : Audit.Batch n), Fits n → Fin n →
    ∀ {c : Audit.Terms n} {t : Term n} (h : Admitted c t),
      Realization.{u,v,w} P a c t h (emit (normalize t))

theorem derive (P : Formats.Presenter C K) (h : Pilot K seed) :
    Consequences.{u,v,w} P := by
  obtain ⟨full,_⟩ := (one_saving _ _).mp h
  have e := (necessary P _).mp h
  have i := Comparison.through (Formats.present P) (Formats.meaning K full)
  exact ⟨e.2,Universal.fundamental.mpr e.2,⟨i⟩,fun ⟨j⟩ => Formats.distinct i j,
    lift_tables P ((represented P).mpr full),
    fun a => Audit.boundary a,fun a c => ⟨Audit.solver a c,Audit.frontier a c⟩,
    fun {_} a b x {_ _} k => implements P h a b x k⟩

theorem one_saved_read (P : Formats.Presenter C K) (seed : Audit.Batch m) :
    Pilot K seed ↔ Saved K seed ∧ Consequences.{u,v,w} P :=
  ⟨fun h => ⟨((necessary P _).mp h).1,derive P h⟩,
    fun ⟨x,k⟩ => (necessary P _).mpr ⟨x,k.structureForced⟩⟩

theorem representation (P : Formats.Presenter C K) (v : Saved K seed) :
    (Pilot K seed ↔ Elementary C) ∧
    (Pilot K seed ↔ ∀ A B, Installs P A B) ∧
    (Pilot K seed ↔ Consequences.{u,v,w} P) := by
  have t := threshold P v
  exact ⟨t.2.1,t.2.2.2.1,derive P,fun k => (forced P v).mpr k.structureForced⟩

end Catena.Custody
