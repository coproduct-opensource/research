import MarkDouble

/-! Count predicates that vanish outside a list, including
function spaces where equality is decided by a finite scan. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {T U : Type}

theorem mapped (f : T → U) {l : List T} (n : l.Nodup)
    (u : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨s,m⟩ := List.nodup_cons.mp n
    apply List.nodup_cons.mpr
    refine ⟨?_,ih m (fun a v b w => u a (.tail _ v) b (.tail _ w))⟩
    intro h
    obtain ⟨y,o,e⟩ := List.mem_map.mp h
    exact s ((u y (.tail _ o) x (.head _) e) ▸ o)

def off (T : Type) : T → Bool := fun _ => false

def setAt [DecidableEq T] (x : T) (f : T → Bool) (y : T) :=
  if y = x then true else f y

def nonzero [DecidableEq T] : List T → List (T → Bool)
  | [] => []
  | x::xs => nonzero xs ++ (off T :: nonzero xs).map (setAt x)

def powers [DecidableEq T] (l : List T) := off T :: nonzero l

variable [DecidableEq T] {l : List T} {f : T → Bool}

theorem doubled (x : T) (l : List T) :
    powers (x::l) = powers l ++ (powers l).map (setAt x) := rfl

theorem power_count (l : List T) : (powers l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [doubled,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ,Nat.mul_two]

theorem not_set (m : f ∈ powers l) (y : T) (h : y ∉ l) : f y = false := by
  induction l generalizing f with
  | nil => simp [powers,nonzero] at m; rw [m]; rfl
  | cons x l ih =>
    rw [doubled] at m
    have fresh : y ∉ l := fun k => h (.tail _ k)
    rcases List.mem_append.mp m with q|q
    · exact ih q fresh
    obtain ⟨g,v,rfl⟩ := List.mem_map.mp q
    have ne : y ≠ x := fun e => h (List.mem_cons.mpr (.inl e))
    rw [setAt,ite_eq_right ne]
    exact ih v fresh

theorem all_flags (f : T → Bool) (h : ∀ y, y ∉ l → f y = false) :
    f ∈ powers l := by
  induction l generalizing f with
  | nil =>
    have e : f = off T := funext fun y => h y (by simp)
    exact e.symm ▸ List.Mem.head _
  | cons x l ih =>
    rw [doubled]
    apply List.mem_append.mpr
    let g := fun y => if y = x then false else f y
    have m : g ∈ powers l := by
      apply ih
      intro y n
      by_cases e : y = x
      · simp [g,e]
      · exact (ite_eq_right e).trans (h y (by simp [e,n]))
    cases b : f x with
    | false =>
      have eq : f = g := by
        funext y
        by_cases e : y = x <;> simp [g,e,b]
      exact .inl (eq.symm ▸ m)
    | true =>
      refine .inr (List.mem_map.mpr ⟨g,m,?_⟩)
      funext y
      by_cases e : y = x <;> simp [setAt,g,e,b]

theorem unique_flags (n : l.Nodup) : (powers l).Nodup := by
  induction l with
  | nil => simp [powers,nonzero]
  | cons x l ih =>
    rw [doubled]
    obtain ⟨e,d⟩ := List.nodup_cons.mp n
    have i := ih d
    refine List.nodup_append.mpr ⟨i,mapped _ i ?_,?_⟩
    · intro f u g v h
      funext y
      by_cases a : y = x
      · exact a.symm ▸ (not_set u _ e).trans (not_set v _ e).symm
      simpa only [setAt,ite_eq_right a] using congrFun h y
    · intro f u g v same
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp v
      have t := congrFun same x
      rw [not_set u _ e] at t
      simp [setAt] at t

theorem nonzero_iff (n : l.Nodup) : f ∈ nonzero l ↔
    f ≠ off T ∧ ∀ y, y ∉ l → f y = false := by
  have h := (List.nodup_cons.mp (unique_flags n)).1
  constructor
  · intro m
    exact ⟨fun k => h (k ▸ m),not_set (f:=f) (.tail _ m)⟩
  · rintro ⟨ne,k⟩
    exact (List.mem_cons.mp (all_flags f k)).resolve_left ne

theorem nonzero_count (l : List T) :
    (nonzero l).length = 2^l.length-1 := by
  have h := power_count l
  rw [powers,List.length_cons] at h
  rw [← h,Nat.add_sub_cancel]

end Catena.Marks
