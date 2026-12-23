import ScopeAblation

/-! Two supports have the same reachable rows. Pairing every row
    with itself hides an erroneous disclosure. Requiring the one
    missing cross-row comparison exposes it. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def tie : Term 2 := ⟨Audit.aFirst,[]⟩

theorem tie_ok : Admitted Audit.tied tie := by
  letI := Audit.allowedDec Audit.tied tie.plan
  exact (admitted _ _).mp (by decide)

def label (b : Bool) : Fin 2 := if b then 1 else 0
def exampleJob (b : Bool) := trial (label b,true)
def observeKey (b : Bool) := record Audit.tied.price (exampleJob b).mem (.issued (label b))

def compareAll : Experiment 2 Bool :=
  ⟨exampleJob,observeKey,fun _ _ => True⟩
def compareSelf : Experiment 2 Bool :=
  ⟨exampleJob,observeKey,Eq⟩

theorem same_rows : (image compareAll).rows = (image compareSelf).rows := rfl

theorem dropped (a : Audit.Batch 2) :
    Confines a Audit.tied tie compareSelf ∧ ¬ Confines a Audit.tied tie compareAll := by
  constructor
  · constructor
    · intro x
      exact ((inert a Audit.tied tie (exampleJob x) (observeKey x) rfl rfl rfl rfl).2.1 ())
    · intro x y h
      change x = y at h
      subst y
      exact compares_itself _ _ _ _ _
  · intro h
    have e := (h.2 false true trivial).1.1 rfl rfl
    exact (by decide : some (0:Fin 2) ≠ some 1) e

theorem no_lift (a : Audit.Batch 2) :
    Separated Audit.tied (normalize tie) (image compareSelf) ∧
    ¬ Separated Audit.tied (normalize tie) (image compareAll) ∧
    ¬ ExactSupport compareAll (image compareSelf) := by
  obtain ⟨x,y⟩ := dropped a
  have v := (confinement_iff _ _ _ (exact_image _)).mp x
  exact ⟨v,mt (confinement_iff _ _ _ (exact_image _)).mpr y,
    fun g => y ((confinement_iff _ _ _ g).mpr v)⟩

def failedJob := trial (0,false)
def falseAllow : Entry 2 := record Audit.free.price failedJob.mem
  (.custody ⟨0,[(0,true)],true,Audit.invoice 1,.share⟩ [] Option.none)

theorem no_permit (a : Audit.Batch 2) :
    ¬ Authorized a Audit.free fast failedJob falseAllow ∧
    ¬ Contained Audit.free (normalize fast) failedJob falseAllow := by
  have d : ¬Authorized a Audit.free fast failedJob falseAllow := by
    intro h
    have k := (h.2.1 (by intro g; contradiction)).2.1
    exact Bool.noConfusion ((Audit.good_iff a _).mp k)
  exact ⟨d,mt (authority_iff _ _ _ _ _).mpr d⟩

end Catena.Custody
