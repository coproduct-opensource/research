import DecisionWire

/-! Semantic changes in the frozen comparison. These controls
    run independently of the later whole-file digest comparisons. -/
namespace Catena.Federation

theorem altered {s : Settings} {r : Row} {b : Branch} (i : Nat)
    (d : (i = 0) ↔ grants s r b = false) :
    edgeCheck (openAt s r) (gates b) i = false := by
  cases h : edgeCheck (openAt s r) (gates b) i
  · rfl
  · have k : grants s r b = true ↔ grants s r b = false :=
      (explanation_sound h).symm.trans d
    cases z : grants s r b <;> simp [z] at k

theorem timing_control :
    grants base (lost false true 4) .cluster = true ∧
    grants base (lost false true 5) .cluster = false ∧
    edgeCheck (openAt base (lost false true 5)) (gates .cluster)
      (status base (lost false true 4) .cluster) = false ∧
    edgeCheck (openAt base (lost false true 4)) (gates .cluster)
      (status base (lost false true 5) .cluster) = false := by decide

theorem audience_control :
    grants base cy .header = true ∧
    grants {base with downstream := true} cy .header = false ∧
    check (action .copy) (openAt {base with downstream := true} cy)
      (.path (gates .header)) = false := by decide

theorem meaning_control :
    grants base ben .header = true ∧
    grants {base with translate := true} ben .header = false ∧
    edgeCheck (openAt {base with translate := true} ben) (gates .header)
      (status base ben .header) = false := by decide

theorem incomplete_cut :
    check (action .copy) (openAt base (lost false true 9))
      (.cut [.appRole,.proxyRole]) = false ∧
    check (action .copy) (openAt base (lost false true 9))
      (.cut [.appRole,.proxyRole,.exception]) = true ∧
    check (action .copy) (openAt base (lost true true 9))
      (.cut [.appRole,.proxyRole,.exception]) = false := by decide

theorem payment_control :
    work (direct true false false) = work (direct false true true) ∧
    rounds (direct true false false) ≠ rounds (direct false true true) ∧
    work (jointDesk true) ≠ work (jointDesk false) ∧
    ¬ (jointDesk false ∈ menus true) := by decide

theorem only_six (s : Settings) :
    (∀ r, Falling r → ∀ b, grants s r b = reference r b) ↔ rejectAt s = 0 :=
  (synthesis s).1.trans ((algorithm_limit s).symm.trans (rejected_iff s).symm)

def writeSheet (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then throw <| IO.userError s!"existing path {dir}"
  IO.FS.createDir dir
  let data := records 1024
  unless data.size == 9855744 do throw <| IO.userError s!"invalid byte count {data.size}"
  IO.FS.writeBinFile (dir.toString ++ "/federation.bin") data

end Catena.Federation
