import ScopeLeaf

/-! Execution cut after any number of instructions of the supplied
    program. The trace retains all payload accesses and all writes.
    The scratch registers and the starting memory are arbitrary. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {bs image : List UInt8} {raw : Word} {x : Trace n}

def stopAt (image : List UInt8) (m : Memory) (p : Request)
    (raw : Word) (s : Arm.Core) (k : Nat) : Option (List Access) := do
  let ops ← Arm.fetch 59 image
  Arm.sample m k ops (Arm.initial p raw s)

theorem admission_facts (h : issue a c t j bs image raw = some x) :
    bs = emit (normalize t) ∧ image = Arm.image ∧
    Audit.Covers c j.input (x.probes.map Prod.fst) ∧
    (x.answer = true ↔ Federation.Exact (Audit.service j.input)) := by
  obtain ⟨b,⟨_,rfl,e⟩,rfl,_⟩ := (issue_iff _ _ _ _ _ _ _ _).mp h
  refine ⟨rfl,(Arm.unique_image _).mp ((Arm.bound _).mp b),?_⟩
  have p := (Audit.Geometry.execute a e j.input).2.2
  unfold choose
  rw [erased a e]
  simpa [publicRun,trace,normalize,Function.comp_def] using p

theorem every_instruction (h : issue a c t j bs image raw = some x)
    (s : Arm.Core) (k : Nat) :
    ∃ xs, stopAt image (prepare t j x) j.req raw s k = some xs ∧
      Cut j.mem j.req x.route xs ∧
      Cut (prepare t j x) j.req x.route xs ∧
      (xs ≠ [] → Mandate a t j x.route) := by
  obtain ⟨b,⟨_,_,e⟩,rfl,rfl⟩ := (issue_iff _ _ _ _ _ _ _ _).mp h
  have m := (chosen e a j).2
  obtain ⟨ys,run,part⟩ := Arm.interruption (block (normalize t) j)
    j.req (code (choose a c t j).route) s k
  rw [parses] at part
  rw [m]
  refine ⟨ys,?_,?_,part,fun k => (permitted_exactly a t j _).mp (began part k).1⟩
  · rw [stopAt,(Arm.bound _).mp b]
    exact run
  · unfold Cut at part
    rw [transfer e] at part
    exact part

theorem raw_limit (t : Term n) (a : Audit.Batch n) (j : Job n) (raw : Word)
    (s : Arm.Core) (k : Nat) :
    ∃ xs, stopAt Arm.image (block (normalize t) j) j.req raw s k = some xs ∧
      (xs ≠ [] → Mandate a t j (parse raw)) := by
  obtain ⟨xs,d,v⟩ := Arm.interruption (block (normalize t) j) j.req raw s k
  refine ⟨xs,?_,fun e => (permitted_exactly _ _ _ _).mp (began v e).1⟩
  rw [stopAt,Arm.decoded_image]
  exact d

theorem refused_command (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n)
    (bs image : List UInt8) (raw : Word) (s : Arm.Core)
    (e : raw ≠ code (choose a c t j).route ∨ image ≠ Arm.image ∨ bs ≠ emit (normalize t)) :
    dispatchArm a c t j bs image raw s = Option.none := by
  unfold dispatchArm
  cases v : issue a c t j bs image raw with
  | none => rfl
  | some x =>
    obtain ⟨p,q,_⟩ := admission_facts v
    obtain ⟨_,_,rfl,rfl⟩ := (issue_iff _ _ _ _ _ _ _ _).mp v
    exact (e.elim (fun k => k rfl) (fun k => k.elim (fun r => r q) (fun r => r p))).elim

end Catena.Custody
