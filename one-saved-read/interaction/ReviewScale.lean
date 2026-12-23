import ReviewBuckets

/-! Separation with setup and output included. n isolated reviews
    access one static indexed store. No reviewer can see another's
    transcript. Each review is for its own hidden service and input. -/
namespace Catena.Audit

variable {n : Nat} {a : Batch n} {d : Desk n}

def regular (n : Nat) : Price n := ⟨fun _ => 0,fun _ => 0⟩
def invoice (l : Nat) : Bill := ⟨3 + l * 22,3 + l * 6⟩

theorem meter (xs : Tape n) : pay (regular n) xs = invoice xs.length := by
  change (Bill.mk (3 + (xs.map (fun _ => 22)).sum)
    (3 + (xs.map (fun _ => 6)).sum)) = _
  rw [List.map_const',List.map_const',List.sum_replicate_nat,List.sum_replicate_nat]
  rfl

def blind (n : Nat) : Plan n := fun _ => List.finRange n
def indexed (n : Nat) : Plan n := fun i => [i]
def Opaque (d : Desk n) := ∀ i j, d.give i = d.give j

theorem blind_form (n : Nat) : Form (blind n) :=
  ⟨fun _ i => ⟨fun _ => rfl,fun _ => List.mem_finRange i⟩,fun _ => List.nodup_finRange _⟩

theorem index_form (n : Nat) : Form (indexed n) :=
  ⟨fun i j => by simp [indexed,eq_comm],fun _ => List.nodup_cons.mpr ⟨List.not_mem_nil,.nil⟩⟩

theorem blind_private (n : Nat) : Opaque (compile (blind n)) :=
  fun i j => (handle_eq (blind_form n) i j).mpr rfl

theorem index_exposes (i j : Fin n) :
    (compile (indexed n)).give i = (compile (indexed n)).give j ↔ i = j := Iff.rfl

theorem blind_paid (i : Fin n) : pay (regular n) (tape (blind n) (i,true)) = invoice n := by
  rw [tape,yes,meter]
  exact congrArg invoice List.length_finRange

theorem index_paid (w : Input n) : pay (regular n) (tape (indexed n) w) = invoice 1 := by
  rw [meter]
  rcases w with ⟨p,b⟩
  cases b
  · exact congrArg invoice (show (tape (indexed n) (p,false)).length = 1 by
      simp [tape,indexed,check,walk,code,bit])
  · rw [tape,yes]; rfl

theorem hard (h : Correct a d) (v : Opaque d) {p : Fin n} {xs : Tape n} {y : Bool}
    (r : d.run (p,true) xs y) :
    n ≤ xs.length ∧ Within (invoice n) (pay (regular n) xs) := by
  have f := count_subset (ys:=xs) (List.nodup_finRange n) (fun i _ => needed h r (v p i))
  rw [List.length_finRange] at f
  rw [meter]
  exact ⟨f,Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _⟩

/-- Per slot, store the indexed row, authorize the endpoint, record
    its handle and place a link in the public table. Then run n
    requests in series. A round is a logical charge, not a clock. -/
def total (bills : Fin n → Bill) : Bill :=
  ⟨n * 4 + ((List.finRange n).map (fun i => (bills i).work)).sum,
   n * 4 + ((List.finRange n).map (fun i => (bills i).time)).sum⟩

def cost (n b : Nat) : Bill := ⟨n * (7 + b * 22),n * (7 + b * 6)⟩

theorem same_total (n b : Nat) : total (fun _ : Fin n => invoice b) = cost n b := by
  simp only [total,List.map_const',List.sum_replicate_nat,List.length_finRange,invoice,cost,
    ← Nat.mul_add,← Nat.add_assoc]

theorem sum_lower (x y : Fin n → Nat) (m : ∀ i, x i ≤ y i) (xs : Tape n) :
    (xs.map x).sum ≤ (xs.map y).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.add_le_add (m i) ih

theorem total_lower {x y : Fin n → Bill} (m : ∀ i, Within (x i) (y i)) :
    Within (total x) (total y) :=
  ⟨Nat.add_le_add_left (sum_lower _ _ (fun i => (m i).1) _) _,
    Nat.add_le_add_left (sum_lower _ _ (fun i => (m i).2) _) _⟩

def Scale (k : Nat) (x : Bill) : Bill := ⟨k*x.work,k*x.time⟩

theorem gap {k : Nat} (g : k * 3 ≤ n) : Within (Scale k (cost n 1)) (cost n n) := by
  have step (u : Nat) (m : 7 + 1 * u ≤ 3 * u) :
      k * (n * (7 + 1*u)) ≤ n * (7 + n*u) := by
    rw [← Nat.mul_assoc,Nat.mul_comm k n,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.mul_le_mul_left k m)
      (by rw [← Nat.mul_assoc]
          exact Nat.le_trans (Nat.mul_le_mul_right u g) (Nat.le_add_left _ _))
  exact ⟨step 22 (by decide),step 6 (by decide)⟩

theorem separation {k : Nat} (g : k * 3 ≤ n) (jobs : Fin n → Desk n)
    (ok : ∀ i, Correct a (jobs i)) (closed : ∀ i, Opaque (jobs i))
    (p : Fin n → Fin n) (xs : Fin n → Tape n) (y : Fin n → Bool)
    (runs : ∀ i, (jobs i).run (p i,true) (xs i) (y i)) :
    let fast := total fun i => pay (regular n) (tape (indexed n) (p i,true))
    let slow := total fun i => pay (regular n) (xs i)
    Correct a (compile (indexed n)) ∧ fast = cost n 1 ∧
    Within (cost n n) slow ∧ Within (Scale k fast) slow := by
  have low := total_lower (fun i => (hard (ok i) (closed i) (runs i)).2)
  rw [same_total] at low
  have e : total (fun i => pay (regular n) (tape (indexed n) (p i,true))) = cost n 1 := by
    simp only [index_paid,same_total]
  exact ⟨authorized a (index_form n),e,low,by rw [e]; exact within_trans (gap g) low⟩

end Catena.Audit
