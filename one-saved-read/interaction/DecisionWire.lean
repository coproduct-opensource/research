import DecisionSheet

/-! Agent-independent certification of the decision table.
    Each installation row identifies its grants, cuts and duties.
    Serialization and comparison use this same executable code. -/
namespace Catena.Federation

def challengesAt : List (Row × Branch) :=
  [(hui,.cluster),(ada,.cluster),(ada,.app),(ada,.header),(ben,.header),(cy,.header)]

def pass (s : Settings) (t : Row × Branch) :=
  decide (grants s t.1 t.2 = reference t.1 t.2)

def rejectAt (s : Settings) := failure (pass s) challengesAt

theorem failure_free {X : Type} (p : X → Bool) (xs : List X) :
    failure p xs = 0 ↔ xs.all p = true := by
  induction xs with
  | nil => simp [failure]
  | cons x xs h =>
    rw [failure,List.all_cons,Bool.and_eq_true,← h]
    cases p x <;> cases failure p xs <;> simp

theorem rejected_iff (s : Settings) :
    (rejectAt s = 0 ↔ Possible s) := by
  rw [rejectAt,failure_free,algorithm_limit,← critical]
  simp only [challengesAt,List.all_cons,List.all_nil,Bool.and_eq_true,
    and_true,pass,decide_eq_true_eq,Basis]
  rfl

def emitRow (s : Settings) (r : Row) (out : ByteArray) : ByteArray :=
  let v := out.push (mask (grants s r))
  branches.foldl (fun a b => a.push (status s r b).toUInt8) v

def flag (b : Bool) : UInt8 := if b then 1 else 0

def entry (s : Settings) (out : ByteArray) : ByteArray :=
  let header := [flag (blueprint s),flag (!(mistakes s).any id),
    flag (decide (s ∈ menus false)),flag (decide (s ∈ menus true)),
    (work s).toUInt8,(rounds s).toUInt8,(rejectAt s).toUInt8]
  (header ++ (mistakes s).map flag).foldl ByteArray.push out

def records (m : Nat) : ByteArray :=
  let first := rows.foldl (fun a r => (a.push (mask (reference r))).push (mask (reach r)))
    ByteArray.empty
  (List.range m).foldl (fun out i =>
    let s := settings i
    rows.foldl (fun a r => emitRow s r a) (entry s out)) first

def summary (s : Settings) :=
  (blueprint s,!(mistakes s).any id,decide (s ∈ menus false),decide (s ∈ menus true))

theorem decisions (s : Settings) :
    ((summary s).1 = true ↔ Possible s) ∧ ((summary s).2.1 = true ↔ Consistent s) ∧
    ((summary s).2.2.1 = true ↔ s ∈ menus false) ∧
    ((summary s).2.2.2 = true ↔ s ∈ menus true) :=
  ⟨(algorithm_limit s).symm,by simp only [summary,Bool.not_eq_true',mistake_criterion],
    decide_eq_true_eq.to_iff,decide_eq_true_eq.to_iff⟩

def emit (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then throw (IO.userError s!"already exists {path}")
  let data := records 1024
  IO.FS.writeBinFile path data
  unless data.size == 2 * 1920 + 1024 * (21 + 5 * 1920) do
    throw (IO.userError s!"unexpected sheet size {data.size}")
  IO.println s!"{rows.length} rows, 1024 installations, {data.size} bytes"

end Catena.Federation
