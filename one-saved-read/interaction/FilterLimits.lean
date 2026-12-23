import OneFilter

/-! Delete one operational requirement at a time. All positive
    strategies below still use the same four-route comparison API. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats

abbrev oneCall := Audit.compile (indexed 2)
abbrev twoCalls := Audit.compile (blind 2)

theorem indexed_ok (a : Batch 2) :
    Correct a oneCall ∧ Channels oneCall 2 ∧ Bounded oneCall 1 := by
  refine ⟨authorized _ (index_form 2),⟨id,fun _ _ => Iff.rfl⟩,?_⟩
  intro w xs y h
  rw [← least (index_form 2) h]
  exact (tape_inside _ _).length_le

theorem slow_ok (a : Batch 2) :
    Correct a twoCalls ∧ Channels twoCalls 1 ∧ Bounded twoCalls 2 := by
  refine ⟨authorized _ (blind_form 2),⟨fun _ => 0,
    fun i j => ⟨fun _ => blind_private _ i j,fun _ => rfl⟩⟩,?_⟩
  intro w xs y h
  rw [← least (blind_form 2) h]
  exact Nat.le_trans (tape_inside _ _).length_le (Nat.le_of_eq List.length_finRange)

def original : Ledger oneCall (file (indexed 2)) where
  save w := w
  remembers _ k := Bool.noConfusion (congrArg Prod.snd k)
  shows _ _ := Iff.rfl

def silent : Ledger twoCalls joint where
  save w := w
  remembers _ k := Bool.noConfusion (congrArg Prod.snd k)
  shows w v := ⟨fun _ => blind_private _ w.1 v.1,fun _ => rfl⟩

theorem no_speed (a : Batch 2) :
    Service still a 1 2 ∧ Reconcile still ∧ ¬ Elementary (frame still) := by
  have r : Reconcile still := without_visible.2.2.2.1
  have t : still.has joint := fun _ _ => rfl
  obtain ⟨h,i,b⟩ := slow_ok a
  exact ⟨⟨twoCalls,h,i,b,joint,t,silent,0,fun _ p f => r p t f _⟩,r,
    without_visible.2.2.2.2⟩

theorem no_filter (a : Batch 2) :
    Fast noMixed a 2 1 ∧ ¬ Service noMixed a 2 1 ∧ ¬ Elementary (frame noMixed) := by
  have t : noMixed.has (file (indexed 2)) := .inr (fun z => ⟨(z,true),rfl⟩)
  obtain ⟨h,i,b⟩ := indexed_ok a
  have k : Fast noMixed a 2 1 := ⟨oneCall,h,i,b,_,t,⟨original⟩⟩
  exact ⟨k,fun u => without_matching.2.2.2.1
    ((criterion (literal noMixed) (by decide) k).1.mp u),without_matching.2.2.2.2⟩

/-- Dropping the hidden response leaves a working position archive
    and exact matching. Its semantics are ordinary finite sets. -/
theorem no_retention (a : Batch 2) :
    Correct a oneCall ∧ Channels oneCall 2 ∧ Bounded oneCall 1 ∧
    (∃ H, publicOnly.has H ∧ ∃ save : Input 2 → H.owner.val,
      (∀ w v, H.report (save w) = H.report (save v) ↔ oneCall.give w.1 = oneCall.give v.1) ∧
      FilterAt publicOnly H (save (0,true))) ∧
    Reconcile publicOnly ∧ Elementary (frame publicOnly) ∧ ¬ Fast publicOnly a 2 1 := by
  obtain ⟨h,i,b⟩ := indexed_ok a
  have t := clear (Finite.slots 2)
  refine ⟨h,i,b,⟨_,t,fun w => w.1,fun _ _ => Iff.rfl,fun _ p f => public_work p t f _⟩,
    public_work,without_gap.2.2.2.2,?_⟩
  rintro ⟨_,y,_,u,s⟩
  exact without_gap.2.2.1 (both_bits y u (by decide) s).1

/-- A record which coalesces two genuinely different handles is too
    coarse. A record which prints the verdict is too revealing. -/
theorem one_way :
    (still.has joint ∧ Reconcile still ∧ (∀ w v : Input 2,
      oneCall.give w.1 = oneCall.give v.1 → joint.report w = joint.report v) ∧
      joint.report ((0:Fin 2),true) = joint.report ((1:Fin 2),true) ∧ oneCall.give 0 ≠ oneCall.give 1) ∧
    (∃ H, publicOnly.has H ∧ ∃ save : Input 2 → H.owner.val,
      (∀ i, save (i,true) ≠ save (i,false)) ∧
      (∀ w v, H.report (save w) = H.report (save v) → oneCall.give w.1 = oneCall.give v.1) ∧
      H.report (save (0,true)) ≠ H.report (save (0,false))) := by
  exact ⟨⟨fun _ _ => rfl,without_visible.2.2.2.1,fun _ _ _ => rfl,rfl,
    (by decide : (0 : Fin 2) ≠ 1)⟩,
    ⟨_,clear (Finite.both (Finite.slots 2) Finite.bit),fun w => w,
      fun _ k => Bool.noConfusion (congrArg Prod.snd k),
      fun _ _ k => congrArg Prod.fst k,fun k => Bool.noConfusion (congrArg Prod.snd k)⟩⟩

end Catena.Audit.Geometry
