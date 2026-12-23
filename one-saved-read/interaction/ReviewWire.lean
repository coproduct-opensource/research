import ReviewControl

/-! The bounded audit comparison. Serialize the actual walk over
    four-route comparisons. The reference has a separate generator. -/
namespace Catena.Audit

variable {n : Nat}

def weighted (n : Nat) : Price n := ⟨fun i => i.val+1,fun i => n-i.val⟩

def study (n : Nat) : Terms n where
  price := weighted n
  grant _ _ := true
  limit _ := ⟨255,255⟩
  privatePair _ _ _ := false

def observed (s : Plan n) (w : Input n) :=
  let h := handle s w.1
  walk (cell (plain n) w) (code (s h))

theorem observation {s : Plan n} (m : s ∈ candidates (study n)) (w : Input n) :
    observed s w = (tape s w,w.2) ∧
    (compile s).run w (tape s w) w.2 ∧
    Within (pay (weighted n) (tape s w)) ⟨255,255⟩ ∧
    (w.2 = true ↔ Federation.Exact (service w)) := by
  obtain ⟨f,h⟩ := (admission (plain n)).mp m
  have run := attain f w
  refine ⟨?_,run,(h.2.1 run).1,((h.1 run).trans (certified _ _))⟩
  simp only [observed,actual,← (f.exactClass _ _).mp (handle_mem f w.1)]
  exact (compiled f _ _ _).mp run

def record (s : Plan n) (w : Input n) : List UInt8 :=
  let (xs,y) := observed s w
  let c := pay (weighted n) xs
  [xs.length.toUInt8] ++ xs.map (fun i => i.val.toUInt8) ++
    List.replicate (n - xs.length) 255 ++
    [if y then 1 else 0, c.work.toUInt8, c.time.toUInt8]

def blockBytes (s : Plan n) :=
  n.toUInt8 :: (List.finRange n).flatMap fun p =>
    (handle s p).val.toUInt8 :: (record s (p,true) ++ record s (p,false))

def earlier : List UInt8 → List UInt8 → Bool
  | [],_ => true
  | _ :: _,[] => false
  | i :: xs,j :: ys => if i = j then earlier xs ys else decide (i.toNat < j.toNat)

abbrev Rows := List (List UInt8)

def merge : Nat → Rows → Rows → Rows
  | 0,xs,ys => xs ++ ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | k+1,i :: xs,j :: ys =>
    if earlier i j then i :: merge k xs (j :: ys) else j :: merge k (i :: xs) ys

theorem merged (k : Nat) (xs ys : Rows) : (merge k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons i xs =>
      cases ys with
      | nil => rw [List.append_nil]; exact List.Perm.refl _
      | cons j ys =>
        rw [merge]
        split
        · exact .cons _ (ih _ _)
        · exact (List.Perm.cons j (ih (i :: xs) ys)).trans List.perm_middle.symm

def arrange : Nat → Rows → Rows
  | 0,xs => xs
  | _+1,[] => []
  | _+1,[x] => [x]
  | k+1,x :: y :: xs =>
    let l := x :: y :: xs
    let (u,v) := l.splitAt (l.length / 2)
    merge l.length (arrange k u) (arrange k v)

theorem preserved (k : Nat) (xs : Rows) : (arrange k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    match xs with
    | [] | [_] => exact List.Perm.refl _
    | i :: j :: ys =>
      simp only [arrange,List.splitAt_eq]
      refine (merged _ _ _).trans (((ih _).append (ih _)).trans ?_)
      rw [List.take_append_drop]

def sheet (n : Nat) :=
  let rows := (candidates (study n)).map blockBytes
  arrange rows.length rows

theorem complete_sheet (n : Nat) :
    (sheet n).Perm ((candidates (study n)).map blockBytes) := preserved _ _

def auditBytes (sizes : List Nat) :=
  sizes.foldl (fun out n => (sheet n).foldl (fun a row =>
    row.foldl ByteArray.push a) out) ByteArray.empty

def emitSheet (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then throw <| IO.userError s!"existing path {dir}"
  IO.FS.createDir dir
  let data := auditBytes [1,2,3,4,5,6]
  unless data.size == 568301 do throw <| IO.userError s!"invalid audit size {data.size}"
  IO.FS.writeBinFile (dir.toString ++ "/audit.bin") data

end Catena.Audit
