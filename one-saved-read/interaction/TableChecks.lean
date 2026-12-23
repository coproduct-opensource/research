import TableDemo

/-! Run the four instructions on each of the frozen custody jobs.
    Include a missing row in each view, an incompatible answer, a
    private reclassification and a false claim of absence. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


open Custody.Trial Audit.Geometry

def sample := visible Finite.bit
def copyRows : Rows sample sample := writeRows (model.ident sample)
def conflict : Rows sample sample :=
  {copyRows with owners := (true,false) :: copyRows.owners}

theorem extra : emit conflict = none ∧
    emit {copyRows with owners := []} = none ∧ emit {copyRows with guests := []} = none :=
  ⟨rfl,rfl,rfl⟩

def alter := step (A:=sample) (B:=sample) (model.ident sample)

theorem invalid : alter (.detail true false) = none ∧ alter (.vacant true false) = none :=
  ⟨rfl,rfl⟩

def test : IO Unit := do
  let mut jobs := 0
  let mut groups := 0
  let mut detached := 0
  let mut fixes := 0
  for z in cases do
    let source := book batch (limits z.script) (policy z).plan
    let some code := emit (writeRows source) | throw <| IO.userError "missing schedule"
    unless code.length = 48 do throw <| IO.userError "wrong schedule length"
    for step in code do
      match step with
      | .group .. => groups := groups+1
      | .vacant .. => detached := detached+1
      | .detail .. => fixes := fixes+1
    let some bs := assemble z | throw <| IO.userError "compiler stopped"
    unless bs = program z do throw <| IO.userError s!"different CA1 at job {jobs+1}"
    jobs := jobs+1
  unless jobs = 1728 ∧ groups = 18432 ∧ detached = 9216 ∧ fixes = 55296 do
    throw <| IO.userError s!"wrong operation counts {jobs}, {groups}, {detached}, {fixes}"
  unless (emit copyRows).isSome && (emit conflict).isNone &&
      (emit {copyRows with owners := []}).isNone && (emit {copyRows with guests := []}).isNone &&
      (alter (.detail true false)).isNone && (alter (.vacant true false)).isNone do
    throw <| IO.userError "row or edit check failed"
  IO.println s!"PASS {jobs} starts, {groups} groups, {detached} vacant, {fixes} details, 5 invalid inputs"

end Catena.Instructions
