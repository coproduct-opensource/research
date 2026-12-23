import MarkUse

/-! Sum a valuation over each distinct slot once, including any
slot representing an amount held in transit, retired or spent. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {T U : Type} [DecidableEq T]

def clean : List T → List T
  | [] => []
  | x::xs => if x ∈ xs then clean xs else x::clean xs

theorem member (x : T) (xs : List T) : x ∈ clean xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [clean]
    split
    · rename_i hit
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun u => u.symm ▸ hit) id⟩
    · simp [ih]

theorem cleaned (xs : List T) : (clean xs).Nodup := by
  induction xs with
  | nil => simp [clean]
  | cons a xs ih =>
    rw [clean]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => absurd ((member _ _).mp h) (by assumption),ih⟩

def rows (A : Catalogue) := clean A.values

theorem listed (A : Catalogue) (x : A.val) : x ∈ rows A :=
  (member _ _).mpr (A.member _)

def mass (A : Catalogue) (v : A.val → Nat) := ((rows A).map v).sum

def value (v : T → Nat) (xs : List T) := (xs.map v).sum

omit [DecidableEq T] in
theorem joined (v : T → Nat) (a b : List T) (x : T) :
    value v (a ++ x::b) = v x + value v (a ++ b) := by
  simp [value,List.sum_append,Nat.add_left_comm]

omit [DecidableEq T] in
theorem charged (v : T → Nat) {l r : List T} (d : l.Nodup) (s : l ⊆ r) :
    value v l ≤ value v r := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (s (.head _))
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d
    have rest : xs ⊆ a ++ b := by
      intro y m
      apply List.mem_append.mpr
      rcases List.mem_append.mp (s (.tail _ m)) with h | h
      · exact .inl h
      rcases List.mem_cons.mp h with rfl | t
      · exact False.elim (fresh m)
      · exact .inr t
    rw [joined]
    exact Nat.add_le_add_left (ih nd rest) _

theorem injected {A B : Catalogue} (f : A.val → B.val) (inj : Function.Injective f)
    (v : B.val → Nat) : mass A (fun x => v (f x)) ≤ mass B v := by
  have d : ((rows A).map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.Pairwise.map f _ (List.nodup_iff_pairwise_ne.mp (cleaned A.values))
    exact fun _ _ ne h => ne (inj h)
  have k := charged (r:=rows B) v d (fun {_} _ => listed _ _)
  simpa only [value,mass,rows,List.map_map,Function.comp_def] using k

theorem covered {A B : Catalogue} (f : A.val → B.val) (onto : Function.Surjective f)
    (v : B.val → Nat) : mass B v ≤ mass A (fun x => v (f x)) := by
  have sub : rows B ⊆ (rows A).map f := by
    intro x _
    obtain ⟨j,rfl⟩ := onto x
    exact List.mem_map.mpr ⟨j,listed _ _,rfl⟩
  have k := charged v (cleaned B.values) sub
  simpa only [value,mass,rows,List.map_map,Function.comp_def] using k

omit [DecidableEq T] in
theorem zero_on (v : T → Nat) (l : List T) (zero : ∀ x ∈ l, v x = 0) :
    value v l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change v x + value v xs = _
    rw [zero _ (.head _),ih (fun y h => zero _ (.tail _ h)),Nat.zero_add]

theorem pinned {A : Catalogue} (x : A.val) (v : A.val → Nat)
    (one : v x = 1) (elsewhere : ∀ z, z ≠ x → v z = 0) :
    mass A v = 1 := by
  have l : (rows A).Nodup := cleaned _
  have m := listed A x
  unfold mass
  change value v (rows A) = _
  generalize rows A = xs at m l ⊢
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨u,d⟩ := List.nodup_cons.mp l
    change v z + value v zs = _
    rcases List.mem_cons.mp m with eq | hit
    · subst z
      rw [one,zero_on v zs (fun y h => elsewhere y (fun t => u (t ▸ h)))]
    · have ne : z ≠ x := fun k => u (k.symm ▸ hit)
      rw [elsewhere _ ne,ih hit d,Nat.zero_add]

omit [DecidableEq T] in
theorem positive (v : T → Nat) (xs : List T) (m : 0 < value v xs) :
    ∃ x ∈ xs, 0 < v x := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero _ m)
  | cons x xs ih =>
    by_cases eq : v x = 0
    · change 0 < v x + value v xs at m
      rw [eq,Nat.zero_add] at m
      obtain ⟨y,u,k⟩ := ih m
      exact ⟨y,.tail _ u,k⟩
    · exact ⟨x,.head _,Nat.pos_of_ne_zero eq⟩

end Catena.Marks
