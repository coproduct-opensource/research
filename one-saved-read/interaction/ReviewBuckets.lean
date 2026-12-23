import ReviewFront

/-! Sharp context capacity. Any naming scheme with at most k distinguishable
    handles and at most b calls per input covers at most k times b slots.
    Division into consecutive blocks realizes the bound. -/
namespace Catena.Audit

variable {n k b : Nat} {d : Desk n} {a : Batch n}

def groupBy {L : Type} [DecidableEq L] (label : Fin n → L) (z : L) :=
  (List.finRange n).filter fun p => decide (z = label p)

theorem in_group {L : Type} [DecidableEq L] (label : Fin n → L) (z : L) (p : Fin n) :
    p ∈ groupBy label z ↔ z = label p := by
  simp [groupBy,List.mem_finRange]

theorem group_once {L : Type} [DecidableEq L] (label : Fin n → L) (z : L) :
    (groupBy label z).Nodup :=
  (List.nodup_finRange _).sublist List.filter_sublist

def byName {L : Type} [DecidableEq L] (label : Fin n → L) : Plan n :=
  fun p => groupBy label (label p)

theorem byName_eq {L : Type} [DecidableEq L] (l : Fin n → L) (p q : Fin n) :
    byName l p = byName l q ↔ l p = l q := by
  constructor
  · intro e
    exact (in_group l _ _).mp (show q ∈ byName l p by rw [e]; exact (in_group l _ _).mpr rfl)
  · exact congrArg (groupBy l)

theorem byName_form {L : Type} [DecidableEq L] (label : Fin n → L) : Form (byName label) :=
  ⟨fun p q => (in_group label (label p) q).trans (byName_eq label p q).symm,
    fun _ => group_once _ _⟩

def Channels (d : Desk n) (k : Nat) :=
  ∃ l : Fin n → Fin k, ∀ i j, l i = l j ↔ d.give i = d.give j

def Bounded (d : Desk n) (b : Nat) :=
  ∀ {w xs y}, d.run w xs y → xs.length ≤ b

theorem cover {l : Fin n → Fin k} (h : Correct a d)
    (e : ∀ i j, l i = l j → d.give i = d.give j) (u : Bounded d b)
    (z : Fin k) : (groupBy l z).length ≤ b := by
  cases t : groupBy l z with
  | nil => exact Nat.zero_le _
  | cons i xs =>
    have m := (in_group l z i).mp (by rw [t]; exact List.mem_cons_self)
    obtain ⟨ys,y,g⟩ := d.returns (i,true)
    rw [← t]
    apply Nat.le_trans _ (u g)
    exact count_subset (group_once _ _) fun j v =>
      needed h g (e i j (m.symm.trans ((in_group _ _ _).mp v)))

theorem combine {X : Type} (f : X → Tape n) (v : ∀ x, (f x).length ≤ b)
    (xs : List X) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (v i)

theorem capacity (h : Correct a d) (v : Channels d k) (u : Bounded d b) :
    n ≤ k * b := by
  obtain ⟨l,e⟩ := v
  have f := combine (groupBy l) (cover h (fun i j => (e i j).mp) u) (List.finRange k)
  rw [List.length_finRange] at f
  rw [← List.length_finRange (n:=n)]
  exact Nat.le_trans (count_subset (List.nodup_finRange _) fun i _ => List.mem_flatMap.mpr
    ⟨_,List.mem_finRange (l i),(in_group _ _ _).mpr rfl⟩) f

theorem width (h : n ≤ k * b) (i : Fin n) : 0 < b := by
  apply Nat.pos_of_ne_zero
  intro t
  have e := Nat.lt_of_lt_of_le i.isLt h
  rw [t,Nat.mul_zero] at e
  exact Nat.not_lt_zero _ e

def block (h : n ≤ k * b) (i : Fin n) : Fin k :=
  ⟨i.val / b,(Nat.div_lt_iff_lt_mul (width h i)).mpr (Nat.lt_of_lt_of_le i.isLt h)⟩

theorem block_size (h : n ≤ k * b) (i : Fin n) :
    (byName (block h) i).length ≤ b := by
  have nz := width h i
  let l := block h
  let f : Fin n → Fin b := fun x => ⟨x.val % b,Nat.mod_lt _ nz⟩
  have sameMod {x y} (a : x ∈ byName l i) (c : y ∈ byName l i) (v : f x = f y) :
      x = y := by
    have u := congrArg Fin.val (((in_group l _ _).mp a).symm.trans ((in_group l _ _).mp c))
    have e : x.val / b = y.val / b := u
    have g : x.val % b = y.val % b := congrArg Fin.val v
    apply Fin.ext
    calc
      x.val = b * (x.val / b) + x.val % b := (Nat.div_add_mod _ _).symm
      _ = b * (y.val / b) + y.val % b := by rw [e,g]
      _ = y.val := Nat.div_add_mod _ _
  have ok : ((byName l i).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun a c ne v => ne (sameMod a c v)) ((byName_form l).once i))
  have r := count_subset (ys:=List.finRange b) ok fun _ _ => List.mem_finRange _
  rw [List.length_finRange,List.length_map] at r
  exact r

theorem tape_inside (s : Plan n) (w : Input n) : (tape s w).Sublist (s w.1) := by
  unfold tape
  generalize s w.1 = xs
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    cases e : bit w i
    · simp [check,code,walk,e]
    · have t : (check w (i :: xs)).1 = i :: (check w xs).1 := by simp [check,code,walk,e]
      rw [t]
      exact .cons_cons _ ih

theorem realize_capacity (a : Batch n) (h : n ≤ k * b) :
    Correct a (compile (byName (block h))) ∧ Channels (compile (byName (block h))) k ∧
    Bounded (compile (byName (block h))) b := by
  have f := byName_form (block h)
  refine ⟨authorized _ f,⟨block h,fun i j =>
    ((handle_eq f i j).trans (byName_eq _ _ _)).symm⟩,?_⟩
  intro w xs y g
  rw [← least f g]
  exact Nat.le_trans (tape_inside _ _).length_le (block_size h _)

theorem boundary (a : Batch n) (k b : Nat) :
    (∃ d, Correct a d ∧ Channels d k ∧ Bounded d b) ↔ n ≤ k * b := by
  constructor
  · rintro ⟨_,h,v,u⟩; exact capacity h v u
  · intro h; exact ⟨_,realize_capacity a h⟩

end Catena.Audit
