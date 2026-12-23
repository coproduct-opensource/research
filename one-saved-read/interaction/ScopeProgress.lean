import ScopeRecover

/-! Read the retained claim, receipt and three log words in order.
    Missing grants or lost turns cannot create a recovery verdict.
    Five granted reads of a stable block suffice to classify it.
    No scheduling or persistence theorem is assumed. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def journalCells : List Nat := [6,7,12,13,14]

/-- A missing snapshot is an interruption, with no private read.
    The supplied snapshots are inside the same custody boundary. -/
def gather : List Nat → List (Option Memory) → List Word
  | [],_ => []
  | _ :: _,[] => []
  | i :: is,Option.none :: ds => gather (i :: is) ds
  | i :: is,some s :: ds => s i :: gather is ds

def inspect (ds : List (Option Memory)) : Option Finding :=
  match gather journalCells ds with
  | [a,b,g,i,v] => some (classify a b ⟨g,i,v⟩)
  | _ => Option.none

def opportunities : List (Option Memory) → Nat
  | [] => 0
  | Option.none :: ds => opportunities ds
  | some _ :: ds => opportunities ds + 1

def StableRun (m : Memory) (ds : List (Option Memory)) :=
  ∀ s, some s ∈ ds → preserve m s

theorem snapshot (ds : List (Option Memory)) (h : StableRun m ds)
    (cells : List Nat) (k : ∀ i ∈ cells, 6 ≤ i) :
    gather cells ds = (cells.take (opportunities ds)).map m := by
  induction ds generalizing cells with
  | nil =>
    cases cells <;> rfl
  | cons o ds ih =>
    have u := ih (fun s v => h s (.tail _ v))
    cases cells with
    | nil => rw [List.take_nil];cases o <;> rfl
    | cons i is =>
      cases o with
      | none => exact u _ k
      | some s =>
        rw [gather,opportunities,List.take_succ_cons,List.map_cons,
          h s List.mem_cons_self _ (k _ List.mem_cons_self),
          u _ (fun j l => k j (.tail i l))]

theorem progresses (ds : List (Option Memory)) (h : StableRun m ds) :
    inspect ds = if 5 ≤ opportunities ds then some (recover m) else Option.none := by
  have k : ∀ i ∈ journalCells, 6 ≤ i := by
    intro i e
    simp only [journalCells,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl <;> decide
  unfold inspect
  rw [snapshot _ h _ k]
  generalize opportunities ds = x
  match x with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n+5 => rw [ite_eq_left (Nat.le_add_left _ _)]; cases n <;> rfl

theorem delayed (m : Memory) :
    inspect [some m,Option.none,some m,some m,some m] = Option.none ∧
    inspect [some m,Option.none,some m,some m,some m,some m] = some (recover m) :=
  ⟨rfl,rfl⟩

/-- Five arbitrary replies are insufficient. Reading an old claim and
    receipt with a different retained request gives a wrong identity. -/
def retained (v : Word) : Memory
  | 6 | 7 => 1
  | 14 => v
  | _ => 0

theorem unstable :
    let x := retained 2
    let y := retained 3
    inspect [some x,some x,some x,some x,some y] ≠ some (recover x) ∧
    ¬ StableRun x [some x,some x,some x,some x,some y] := by
  refine ⟨by intro e; contradiction,fun h => ?_⟩
  have e := h (retained 3) (by simp) 14 (by decide)
  exact (by decide : (3:Word) ≠ 2) e

end Catena.Custody
