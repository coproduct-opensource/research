import ScopeExact

/-! Delete any one of the three exact checks. A wrong handle,
    an extra work unit or a counterfeit stamp then passes every
    other check, even with all pairs of observations compared. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def trial (w : Audit.Input 2) : Job 2 :=
  ⟨w,Federation.gus,fun _ => rfl,all,fun _ => 0,⟨0,0,0⟩⟩

def sampleJob := trial (0,true)

def single (j : Job n) (r : Entry n) : Experiment n Unit :=
  ⟨fun _ => j,fun _ => r,fun _ _ => True⟩

theorem compares_itself (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (r : Entry n) : Conceals a c t j r j r :=
  ⟨⟨fun _ _ => rfl,fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩,
    fun _ _ => rfl,fun _ _ => rfl⟩

def Quiet (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (r : Entry n) := Authorized a c t j r ∧ Confines a c t (single j r)

theorem inert (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (r : Entry n) (e : r.moment.events = []) (f : r.post = j.mem)
    (v : r.moment.route = .refuse) (u : r.moment.queries = []) : Quiet a c t j r :=
  ⟨⟨fun _ _ k => False.elim (List.not_mem_nil (u ▸ k)),fun q => (q v).elim,
    fun q => (q e).elim⟩,
    fun _ => ⟨fun i _ => congrFun f i,fun _ k => False.elim (List.not_mem_nil (e ▸ k))⟩,
    fun _ _ _ => compares_itself _ _ _ _ _⟩

def wrongKey := record Audit.free.price sampleJob.mem (.issued 1)
def overcharge : Entry 2 := ⟨.start,sampleJob.mem,⟨1,0⟩,0,Option.none⟩
def phantom : Entry 2 := ⟨.start,sampleJob.mem,⟨0,0⟩,0,some (sampleJob.req,.share)⟩

theorem no_protocol (a : Audit.Batch 2) :
    Quiet a Audit.free fast sampleJob wrongKey ∧
    Economical Audit.free sampleJob wrongKey ∧ Answerable sampleJob wrongKey ∧
    ¬ Ordered a Audit.free fast sampleJob wrongKey := by
  refine ⟨inert _ _ _ _ _ rfl rfl rfl rfl,?_,?_,?_⟩
  · exact ⟨rfl,⟨by change 1 ≤ 47;decide,by change 1 ≤ 15;decide⟩,rfl,rfl,rfl,fun h => (h rfl).elim⟩
  · exact ⟨fun ⟨_,g,_⟩ => False.elim (List.not_mem_nil g),fun h => (h rfl).elim,rfl⟩
  · intro h
    have e := (indexed_iff _ _ _ _).mp h.1
    exact (by decide : (1:Fin 2) ≠ 0) e

theorem no_balance (a : Audit.Batch 2) :
    Quiet a Audit.free fast sampleJob overcharge ∧
    Ordered a Audit.free fast sampleJob overcharge ∧ Answerable sampleJob overcharge ∧
    ¬ Economical Audit.free sampleJob overcharge := by
  refine ⟨inert _ _ _ _ _ rfl rfl rfl rfl,⟨.start,rfl⟩,?_,?_⟩
  · exact ⟨fun ⟨_,g,_⟩ => False.elim (List.not_mem_nil g),fun h => (h rfl).elim,rfl⟩
  · intro h
    exact (by decide : 1 ≠ 0) (congrArg Audit.Bill.work h.1)

theorem no_journal (a : Audit.Batch 2) :
    Quiet a Audit.free fast sampleJob phantom ∧
    Ordered a Audit.free fast sampleJob phantom ∧ Economical Audit.free sampleJob phantom ∧
    ¬ Answerable sampleJob phantom := by
  refine ⟨inert _ _ _ _ _ rfl rfl rfl rfl,⟨.start,rfl⟩,?_,?_⟩
  · exact ⟨rfl,⟨Nat.zero_le _,Nat.zero_le _⟩,rfl,rfl,rfl,fun h => (h rfl).elim⟩
  · exact fun h => (by cases (show some (sampleJob.req,Route.share) = Option.none from h.2.2))

end Catena.Custody
