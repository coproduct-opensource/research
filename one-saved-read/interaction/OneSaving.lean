import ReviewBook

/-! A single accepting execution that skips even one row suffices.
    The gain need not be uniform, deterministic or typical. The
    operational formulation puts no upper bound on the handle count. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {n : Nat} {d : Desk n} {a : Batch n} {K : Kit}

def Saving (d : Desk n) := ∃ p xs y, d.run (p,true) xs y ∧ xs.length < n

def Pilot (K : Kit) (a : Batch n) :=
  ∃ d, Correct a d ∧ Saving d ∧
    ∃ H, K.has H ∧ ∃ l : Ledger d H, ∃ i, FilterAt K H (l.save (i,true))

theorem different (h : Correct a d) (v : Saving d) (i : Fin n) :
    ∃ j, d.give i ≠ d.give j := by
  letI := d.eq
  by_cases t : ∃ j, d.give i ≠ d.give j
  · exact t
  have same (j : Fin n) : d.give i = d.give j := by
    by_cases e : d.give i = d.give j
    · exact e
    · exact (t ⟨j,e⟩).elim
  obtain ⟨p,xs,y,r,g⟩ := v
  have o : Opaque d := fun j k => (same j).symm.trans (same k)
  exact (Nat.not_le_of_lt g (hard h o r).1).elim

theorem at_least_two (h : Correct a d) (v : Saving d) : 1 < n := by
  obtain ⟨p,xs,y,r,g⟩ := v
  exact Nat.lt_of_le_of_lt (List.length_pos_of_mem (needed h r (q:=p) rfl)) g

theorem one_saving (K : Kit) (a : Batch n) :
    Pilot K a ↔ Formats.Complete K ∧ 1 < n := by
  constructor
  · rintro ⟨d,h,v,H,t,l,i,f⟩
    obtain ⟨j,u⟩ := different h v i
    have e : H.report (l.save (i,true)) ≠ H.report (l.save (j,true)) :=
      fun k => u ((l.shows _ _).mp k)
    exact ⟨from_filter t ((l.shows (i,true) (i,false)).mpr rfl)
      (l.remembers i) e f,at_least_two h v⟩
  · rintro ⟨full,g⟩
    obtain ⟨H,t,⟨l⟩⟩ := storage full (indexed n)
    let p : Fin n := ⟨1,g⟩
    have r := attain (index_form n) (p,true)
    have len : (tape (indexed n) (p,true)).length = 1 := by rw [tape,yes]; rfl
    exact ⟨Audit.compile (indexed n),authorized _ (index_form n),
      ⟨p,_,_,r,len.symm ▸ g⟩,H,t,l,p,fun _ u f => recovered full u t f _⟩

/-- This equality is a data test at a real report, even if the
    ambient format has extra reports without private preimages. -/
theorem strict_change (h : Correct a d) (v : Saving d) {s : Plan n} (r : Refines s d) :
    ∃ i j, (s i).length < (blind n i).length ∧
      (demand a s).guest (handle s i) j = false ∧
      (demand a (blind n)).guest (handle (blind n) i) j = true := by
  obtain ⟨p,xs,_,u,e⟩ := v
  obtain ⟨j,t⟩ := different h ⟨p,xs,_,u,e⟩ p
  have miss : j ∉ s p := fun m => t ((r.handle _ _).mp ((r.form.exactClass _ _).mp m))
  have small : (s p).length ≤ xs.length := count_subset (r.form.once _) fun i b =>
    needed h u ((r.handle p i).mp ((r.form.exactClass _ _).mp b))
  refine ⟨p,j,?_,Bool.eq_false_iff.mpr (fun k => miss ((public_schedule a r.form p j).mp k)),
    (public_schedule a (blind_form n) p j).mpr (List.mem_finRange _)⟩
  exact Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt small e) (List.length_finRange (n:=n)).symm

theorem all_budgets {m : Nat} (jobs : Batch m) (h : Pilot K a) (k b : Nat) (g : b < m) :
    Service K jobs k b ↔ m ≤ k*b :=
  (service_threshold g jobs k K).trans
    ⟨And.right,fun t => ⟨((one_saving _ _).mp h).1,t⟩⟩

end Catena.Audit.Geometry
