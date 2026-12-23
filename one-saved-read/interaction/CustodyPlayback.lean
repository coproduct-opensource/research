import CustodyCases

/-! Two independent walks over observables. The reference takes
    prefixes of the guarded audit and logical store. The second walk
    stops the CA1 interpreter and decoded ARM leaf. Hardware offsets
    in the companion experiment are separate from retired counts. -/
set_option backward.match.sparseCases false
namespace Catena.Custody.Trial

open Catena.Interaction.Storage Catena.Interaction.Storage.Record
open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

def markers (z : Test) : List Point :=
  let x := choose batch (limits z.script) (policy z) z.job
  let events := (applyRequest z.job.mem z.job.req x.route).events
  [.start,.issued] ++ ((List.range (x.probes.length+1)).map Point.reads) ++
    ((List.range (events.length+1)).map Point.custody) ++ [.returned]

def retire (z : Test) (route : Route) : List Nat :=
  match route with
  | .refuse => [0]
  | .share => [0,27,28,29,30,35,if z.job.req.index = 0 then 37 else 36]
  | .copy =>
    [0,28,29,30,31,34,35] ++ (if extent z.job.mem = 1 then [40,42] else [38,39,42,44])

def schedule (z : Test) (x : Trace 2) : List When :=
  [.initial,.dispatch] ++ ((List.range (x.probes.length+1)).map When.probe) ++
    ((retire z x.route).map When.instruction) ++ [.returned]

def stages (z : Test) : Option (List (Entry 2)) := do
  let x ← interpret (limits z.script).price (Audit.handle (order z.script) z.job.input.1)
    (Audit.cell batch z.job.input) (liveAt z.job) (program z)
  (schedule z x).mapM (exec z)

def review (z : Test) (serial : Nat) (pt : Point) (bs : Bytes) :=
  inspectSlip serial batch (limits z.script) (policy z) z.job pt bs

theorem check_row (z : Test) (serial : Nat) (pt : Point) (bs : Bytes) :
    (review z serial pt bs).isSome = true ↔
      ∃ r, Path batch (limits z.script) (policy z) z.job r ∧ mark r.moment = pt ∧
        bs = receiptBytes z serial r := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨rfl,_,_,r,v,e,rfl⟩ := (decoded_iff _ _ _ _ _ _ _ _).mp h
    exact ⟨r,(realization v).2,e,rfl⟩
  · rintro ⟨r,v,e,rfl⟩
    exact ⟨_,(decoded_iff _ _ _ _ _ _ _ _).mpr
      ⟨rfl,two,safe_case z,r,(all_cuts two (safe_case z) batch z.job regs r).1.mpr v,e,rfl⟩⟩

def agrees (z : Test) (serial : Nat) (pt : Point) (r : Entry 2) :=
  decide (mark r.moment = pt) && (review z serial pt (receiptBytes z serial r)).isSome

theorem verified_case (z : Test) (serial : Nat) (r : Entry 2) (pt : Point)
    (h : Respect z.job r) :
    agrees z serial pt r = true ↔ Path batch (limits z.script) (policy z) z.job r ∧
      mark r.moment = pt := by
  rw [agrees,Bool.and_eq_true_iff,decide_eq_true_eq,check_row]
  constructor
  · rintro ⟨e,x,v,_,f⟩
    obtain rfl := (faithful_receipt _ _ _ _ _ h (respects v)).mp f
    exact ⟨v,e⟩
  · rintro ⟨v,e⟩
    exact ⟨e,_,v,e,rfl⟩

end Catena.Custody.Trial
