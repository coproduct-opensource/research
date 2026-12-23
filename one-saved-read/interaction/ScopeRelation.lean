import ScopePairs

/-! A behavior may correlate two runs through private state. Its
    extensional image needs a relation on rows as well as the rows.
    Source witnesses may collapse. Each required pair must lift as a
    pair. No independent choice of preimages is used. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

universe u

structure Experiment (n : Nat) (X : Type u) where
  job : X → Job n
  out : X → Entry n
  related : X → X → Prop

structure Support (n : Nat) where
  rows : Behavior n
  joint : Job n → Entry n → Job n → Entry n → Prop

variable {X : Type u} {E : Experiment n X} {S : Support n}

def image (E : Experiment n X) : Support n where
  rows j r := ∃ x, E.job x = j ∧ E.out x = r
  joint j r k z := ∃ x y, E.related x y ∧ E.job x = j ∧ E.out x = r ∧
    E.job y = k ∧ E.out y = z

def ForRows (S : Support n) (F : Job n → Entry n → Prop) :=
  ∀ j r, S.rows j r → F j r

def ForPairs (S : Support n) (F : Job n → Entry n → Job n → Entry n → Prop) :=
  ∀ j r k z, S.joint j r k z → F j r k z

def ExactSupport (E : Experiment n X) (S : Support n) :=
  (∀ j r, S.rows j r ↔ (image E).rows j r) ∧
  ∀ j r k z, S.joint j r k z ↔ (image E).joint j r k z

theorem exact_image (E : Experiment n X) : ExactSupport E (image E) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

theorem row_transport (e : ExactSupport E S)
    {A B : Job n → Entry n → Prop} (m : ∀ j r, A j r ↔ B j r) :
    (∀ x, A (E.job x) (E.out x)) ↔ ForRows S B := by
  constructor
  · intro k j r h
    obtain ⟨x,rfl,rfl⟩ := (e.1 _ _).mp h
    exact (m _ _).mp (k x)
  · intro k x
    exact (m _ _).mpr (k _ _ ((e.1 _ _).mpr ⟨x,rfl,rfl⟩))

theorem pair_transport (e : ExactSupport E S)
    {A B : Job n → Entry n → Job n → Entry n → Prop}
    (m : ∀ j r k z, A j r k z ↔ B j r k z) :
    (∀ x y, E.related x y → A (E.job x) (E.out x) (E.job y) (E.out y)) ↔
    ForPairs S B := by
  constructor
  · intro f j r k z h
    obtain ⟨x,y,p,rfl,rfl,rfl,rfl⟩ := (e.2 _ _ _ _).mp h
    exact (m _ _ _ _).mp (f x y p)
  · intro f x y p
    exact (m _ _ _ _).mpr (f _ _ _ _ ((e.2 _ _ _ _).mpr ⟨x,y,p,rfl,rfl,rfl,rfl⟩))

/-- Equality of chain relations is characterized by preservation of
    all positive row and all positive pair tests, constructively. -/
theorem adequate (E : Experiment n X) (S : Support n) :
    ExactSupport E S ↔
      (∀ A, ForRows (image E) A ↔ ForRows S A) ∧
      (∀ A, ForPairs (image E) A ↔ ForPairs S A) := by
  constructor
  · intro e
    exact ⟨fun _ => ⟨fun f j r h => f j r ((e.1 _ _).mp h),
      fun f j r h => f j r ((e.1 _ _).mpr h)⟩,
      fun _ => ⟨fun f j r k z h => f j r k z ((e.2 _ _ _ _).mp h),
        fun f j r k z h => f j r k z ((e.2 _ _ _ _).mpr h)⟩⟩
  · rintro ⟨p,q⟩
    exact ⟨fun j r => ⟨(p _).mp (fun _ _ h => h) j r,(p S.rows).mpr (fun _ _ h => h) j r⟩,
      fun j r k z => ⟨(q _).mp (fun _ _ _ _ h => h) j r k z,
        (q S.joint).mpr (fun _ _ _ _ h => h) j r k z⟩⟩

end Catena.Custody
