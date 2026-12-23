import ReviewSearch

/-! The ordered plans form an antichain. Forcing equal or lower costs
    on every refusal fixes the order, one position at a time. -/
namespace Catena.Audit

variable {n : Nat} {p q : Fin n} {xs ys : Tape n}

def mass (c : Price n) (xs : Tape n) := (xs.map c.units).sum
def untilBad (c : Price n) (p : Fin n) (xs : Tape n) :=
  mass c (check (p,false) xs).1

theorem positive (c : Price n) (i : Fin n) : 0 < c.units i :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)

theorem reached (c : Price n) (m : p ∈ xs) : c.units p ≤ untilBad c p xs := by
  obtain ⟨as,bs,f,k⟩ := first m
  rw [untilBad,f,no p _ _ k]
  simp only [mass,List.map_append,List.sum_append,List.map_cons,List.map_nil]
  exact Nat.le_add_left _ _

theorem passed_head (c : Price n) (e : p ≠ q) (xs : Tape n) :
    untilBad c p (q :: xs) = c.units q + untilBad c p xs := by
  simp [untilBad,mass,check,bit,walk,code,e]

theorem failed_head (c : Price n) (p : Fin n) (xs : Tape n) :
    untilBad c p (p :: xs) = c.units p := by
  simp [untilBad,mass,check,bit,walk,code]

theorem ordered (c : Price n) (d : ys.Nodup) (sub : ys ⊆ xs)
    (paid : mass c xs ≤ mass c ys)
    (deadline : ∀ p ∈ ys, untilBad c p xs ≤ untilBad c p ys) : xs = ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons i xs =>
      have t : 0 < mass c (i :: xs) :=
        Nat.lt_of_lt_of_le (positive c i) (Nat.le_add_right _ _)
      exact False.elim (Nat.not_le_of_lt t paid)
  | cons i ys ih =>
    cases xs with
    | nil => exact False.elim (List.not_mem_nil (sub List.mem_cons_self))
    | cons j xs =>
      have firstSlot : i = j := by
        by_cases e : i = j
        · exact e
        have seen := reached c ((List.mem_cons.mp (sub List.mem_cons_self)).resolve_left e)
        have k := deadline i List.mem_cons_self
        rw [failed_head,passed_head c e] at k
        exact False.elim (Nat.not_le_of_lt
          (Nat.lt_of_le_of_lt seen (Nat.lt_add_of_pos_left (positive c j))) k)
      subst j
      obtain ⟨k,z⟩ := List.nodup_cons.mp d
      have diff (p : Fin n) (b : p ∈ ys) : p ≠ i := fun f => k (f ▸ b)
      refine congrArg (List.cons i) (ih z ?_ (Nat.le_of_add_le_add_left paid) ?_)
      · intro p b
        exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ b))).resolve_left (diff p b)
      · intro p b
        have v := deadline p (List.mem_cons_of_mem _ b)
        rw [passed_head c (diff p b),passed_head c (diff p b)] at v
        exact Nat.le_of_add_le_add_left v

theorem antichain {s t : Plan n} {c : Price n} (f : Form s) (g : Form t)
    (b : Better c s t) : s = t := by
  funext p
  have extendsClass (q : Fin n) (m : q ∈ t p) : s p = s q :=
    b.1 (p,true) (q,true) .dispatch ((g.exactClass p q).mp m)
  have bound (i : Fin n) (k : Bool) :
      mass c (check (i,k) (s i)).1 ≤ mass c (check (i,k) (t i)).1 :=
    Nat.le_of_add_le_add_left (b.2 (i,k)).1
  refine ordered c (g.once p) (fun q m => (f.exactClass p q).mpr (extendsClass q m)) ?_ ?_
  · have v := bound p true
    rw [yes,yes] at v
    exact v
  · intro q m
    rw [extendsClass q m,(g.exactClass p q).mp m]
    exact bound q false

end Catena.Audit
