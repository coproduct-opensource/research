import ReviewFragments
import ReviewSplit

/-! A strict budget forces a public distinction. Retaining the
    verdict privately forces a hidden one. Together with ordinary
    table matching this determines every finite two-view format. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {K : Kit} {n k b : Nat} {d : Desk n} {a : Batch n}

/-- A ledger can keep private records under any names. It can
    distinguish the two results at each position. Its public record
    distinguishes exactly the initial handles. -/
structure Ledger (d : Desk n) (H : Site) where
  save : Input n → H.owner.val
  remembers : ∀ i, save (i,true) ≠ save (i,false)
  shows : ∀ w v, H.report (save w) = H.report (save v) ↔ d.give w.1 = d.give v.1

def Recorded (K : Kit) (d : Desk n) :=
  ∃ H, K.has H ∧ Nonempty (Ledger d H)

def Fast (K : Kit) (a : Batch n) (k b : Nat) :=
  ∃ d, Correct a d ∧ Channels d k ∧ Bounded d b ∧ Recorded K d

theorem separates (p : Fin n) (h : Correct a d) (u : Bounded d b) (s : b < n) :
    ∃ j, d.give p ≠ d.give j := by
  letI := d.eq
  by_cases t : ∃ j, d.give p ≠ d.give j
  · exact t
  obtain ⟨xs,_,r⟩ := d.returns (p,true)
  have sub : List.finRange n ⊆ xs := by
    intro j _
    have eq : d.give p = d.give j := by
      by_cases e : d.give p = d.give j
      · exact e
      · exact (t ⟨j,e⟩).elim
    exact needed h r eq
  have m := count_subset (List.nodup_finRange _) sub
  rw [List.length_finRange] at m
  exact (Nat.not_le_of_lt s (Nat.le_trans m (u r))).elim

def publicPair (H : Site) (x y : H.owner.val) : Move (visible Finite.bit) H where
  owner := fun b : Bool => if b then x else y
  guest := fun b : Bool => if b then H.report x else H.report y
  preserves := fun b : Bool => by cases b <;> rfl

theorem two_values {Z : Type} {x y : Z} (d : x ≠ y) :
    Function.Injective (fun b : Bool => if b then x else y) := by
  intro s t e
  cases s <;> cases t
  · rfl
  · exact (d (Eq.symm e)).elim
  · exact (d e).elim
  · rfl

theorem both_bits (h : Correct a d) (u : Bounded d b) (s : b < n) (r : Recorded K d) :
    Formats.Private K ∧ Recordable K (visible Finite.bit) := by
  obtain ⟨H,z,⟨l⟩⟩ := r
  let i : Fin n := ⟨b,s⟩
  obtain ⟨j,e⟩ := separates i h u s
  have m : H.report (l.save (i,true)) ≠ H.report (l.save (j,true)) :=
    fun q => e ((l.shows _ _).mp q)
  exact ⟨⟨H,z,_,_,l.remembers i,(l.shows _ _).mpr rfl⟩,
    ⟨H,z,publicPair H (l.save (i,true)) (l.save (j,true)),(monic_iff _).mpr
      ⟨two_values (fun q => m (congrArg H.report q)),two_values m⟩⟩⟩

theorem storage (full : Formats.Complete K) (s : Plan n) :
    Recorded K (Audit.compile s) := by
  obtain ⟨H,z,⟨i⟩⟩ := full (file s)
  have own (w : Input n) : i.to.owner (i.back.owner w) = w :=
    congrArg (fun f : Move (file s) (file s) => f.owner w) i.returnTrip
  have report (p : Fin n) : i.to.guest (i.back.guest p) = p :=
    congrArg (fun f : Move (file s) (file s) => f.guest p) i.returnTrip
  refine ⟨H,z,⟨fun w => i.back.owner w,?_,?_⟩⟩
  · intro p m
    have e := (own (p,true)).symm.trans ((congrArg i.to.owner m).trans (own (p,false)))
    exact Bool.noConfusion (congrArg Prod.snd e)
  · intro w v
    constructor
    · intro e
      have r := (i.back.preserves w).symm.trans (e.trans (i.back.preserves v))
      exact (report (handle s w.1)).symm.trans ((congrArg i.to.guest r).trans (report (handle s v.1)))
    · intro e
      exact (i.back.preserves w).trans ((congrArg i.back.guest e).trans
        (i.back.preserves v).symm)

theorem pressure (s : b < n) (a : Batch n) (k : Nat) (K : Kit) :
    Reconcile K ∧ Fast K a k b ↔ Formats.Complete K ∧ n ≤ k * b := by
  constructor
  · rintro ⟨r,d,h,l,u,w⟩
    obtain ⟨p,v⟩ := both_bits h u s w
    exact ⟨expose p v r,capacity h l u⟩
  · rintro ⟨full,t⟩
    obtain ⟨h,l,u⟩ := realize_capacity a t
    exact ⟨recovered full,_,h,l,u,storage full _⟩

theorem sharp (a : Batch 2) (K : Kit) :
    Reconcile K ∧ Fast K a 2 1 ↔ Formats.Complete K :=
  (pressure (by decide : 1 < 2) a 2 K).trans
    ⟨And.left,fun h => ⟨h,by decide⟩⟩

end Catena.Audit.Geometry
