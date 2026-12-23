import ReviewTransfer

/-! A change of handles keeps the underlying inputs fixed. For these
    changes the n actual failure tests suffice to detect exactness on
    every predicate. On live reports the same condition is measurable
    by the optimal number of successful probes. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

variable {n : Nat} {s t : Plan n}

structure Change (s t : Plan n) where
  rename : Fin n → Fin n
  lawful : ∀ i, handle t i = rename (handle s i)

def Change.map (f : Change s t) : Move (file s) (file t) :=
  ⟨fun w : Input n => w,f.rename,fun w => f.lawful w.1⟩

def Change.Live (f : Change s t) := ∀ z q, handle t q = f.rename z → ∃ i, handle s i = z

theorem detects (f : Change s t) (a : Batch n) :
    Lifts f.map ↔ Reuses f.map (failed a) := by
  refine ⟨fun h => (every_ticket _).mp h _ _,?_⟩
  intro r z w e
  have m : (demand a s).guest z w.1 = true :=
    (r z w.1).trans ((audience a t _ _).mpr e)
  exact ⟨w,(audience _ _ _ _).mp m,rfl⟩

theorem closed_family (f : Change s t) (a : Batch n) :
    Reuses f.map (failed a) ↔ ∀ k, ∀ p : (file t).owner.val → Fin k → Bool,
      Reuses f.map p :=
  (detects f a).symm.trans (every_ticket _)

theorem contained (f : Change s t) (x : Form s) (y : Form t) (i : Fin n) :
    s i ⊆ t i := by
  intro j m
  have e := (handle_eq x i j).mpr ((x.exactClass i j).mp m)
  exact (y.exactClass i j).mpr ((handle_eq y i j).mp
    ((f.lawful i).trans ((congrArg f.rename e).trans (f.lawful j).symm)))

theorem saved (f : Change s t) (x : Form s) (y : Form t)
    {i j : Fin n} (a : j ∈ t i) (b : j ∉ s i) : (s i).length < (t i).length := by
  have sub : j :: s i ⊆ t i := by
    intro k m
    rcases List.mem_cons.mp m with rfl|z
    · exact a
    · exact contained f x y i z
  exact count_subset (List.nodup_cons.mpr ⟨b,x.once i⟩) sub

theorem size_test (f : Change s t) (v : f.Live) (x : Form s) (y : Form t) :
    Lifts f.map ↔ ∀ i, (s i).length = (t i).length := by
  constructor
  · intro h i
    have sub : t i ⊆ s i := by
      intro j m
      have k := (handle_eq y i j).mpr ((y.exactClass _ _).mp m)
      have e := (detects f (plain n)).mp h (handle s i) j
      have z := (audience (plain n) t _ _).mpr (k.symm.trans (f.lawful i))
      exact (public_schedule (plain n) x _ _).mp (e.trans z)
    exact Nat.le_antisymm (count_subset (x.once i) (contained f x y i))
      (count_subset (y.once i) sub)
  · intro h z w u
    obtain ⟨i,r⟩ := v z w.1 u
    have tmem := (y.exactClass i w.1).mpr ((handle_eq y i w.1).mp
      ((f.lawful i).trans ((congrArg f.rename r).trans (Eq.symm u))))
    cases occurs w.1 (s i) with
    | isTrue m => exact ⟨w,((handle_eq x i w.1).mpr ((x.exactClass i w.1).mp m)).symm.trans r,rfl⟩
    | isFalse m => exact (Nat.ne_of_lt (saved f x y tmem m) (h i)).elim

theorem reuse_or_save (f : Change s t) (v : f.Live) (x : Form s) (y : Form t) :
    (∀ k, ∀ p : (file t).owner.val → Fin k → Bool, Reuses f.map p) ∨
    ∃ i, (s i).length < (t i).length := by
  by_cases eq : ∀ i, (s i).length = (t i).length
  · exact .inl ((every_ticket _).mp ((size_test f v x y).mpr eq))
  · right
    by_cases e : ∃ i, (s i).length < (t i).length
    · exact e
    · exact (eq (fun i => Nat.le_antisymm
        (count_subset (x.once i) (contained f x y i))
        (Nat.le_of_not_lt (fun h => e ⟨i,h⟩)))).elim

end Catena.Audit.Geometry
