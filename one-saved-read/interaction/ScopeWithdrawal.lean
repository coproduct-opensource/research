import ScopeResume

/-! Recheck at use. Losing the cloud group need not withdraw the
    independent copy grant. Grant narrowing cannot turn an
    unsatisfied mandate into a satisfied one. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def Job.narrow (j : Job n) (v : Offer) : Job n := {j with limit := both j.limit v}

theorem fewer (a : Audit.Batch n) (t : Term n) (j : Job n) (o : Offer) (q : Route) :
    Mandate a t (j.narrow o) q ↔ Mandate a t j q ∧ perform o q = true := by
  simp only [Mandate,Job.narrow,parts]
  exact ⟨fun ⟨p,h,g,⟨l,v⟩,r⟩ => ⟨⟨p,h,g,l,r⟩,v⟩,
    fun ⟨⟨p,h,g,l,r⟩,v⟩ => ⟨p,h,g,⟨l,v⟩,r⟩⟩

theorem withdrawal (a : Audit.Batch n) (h : Admitted c t) (j : Job n) :
    (choose a c t (j.narrow none)).route = .refuse := by
  apply Decidable.byContradiction
  intro g
  have k := ((fewer _ _ _ _ _).mp (route_allowed h _ g)).2
  have impossible (q : Route) : perform none q ≠ true := by cases q <;> decide
  exact impossible _ k

def loan : Memory
  | 0 => 9
  | 1 | 2 | 4 | 5 => 1
  | 3 => 2
  | 8 => 11
  | 9 => 12
  | 10 => 21
  | 11 => 22
  | _ => 0

def testJob (keepCopy : Bool) (time : Nat) : Job 2 :=
  ⟨(0,true),{ Federation.ada with exception := keepCopy, tick := time },
    by intro h;contradiction,all,loan,⟨9,0,73⟩⟩

theorem independent_copy (a : Audit.Batch 2) :
    (choose a Audit.tied tie (testJob false 2)).route = .share ∧
    (choose a Audit.tied tie (testJob false 3)).route = .refuse ∧
    (choose a Audit.tied tie (testJob true 3)).route = .copy ∧
    (choose a Audit.tied tie ((testJob true 3).narrow none)).route = .refuse := by
  simp only [dispatches a tie_ok]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem stale_approval (a : Audit.Batch 2) (s : Arm.Core) :
    let u := testJob false 2
    let v := testJob false 3
    Arm.execute Arm.image (block (normalize tie) v) v.req
      (code (choose a Audit.tied tie u).route) s = some Record.reject := by
  dsimp only
  rw [Arm.machine installed_image,(independent_copy a).1]
  rfl

end Catena.Custody
