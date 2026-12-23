import ReviewTicket

/-! A static all-input grant check can be too strong after earlier
    positive replies. The live veto ticket tests just those inputs
    which still agree with the public prefix. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

variable {n : Nat} {s : Plan n} {c : Terms n}

def live (w : Input n) (xs : Tape n) := xs.all (bit w)

def veto (c : Terms n) (xs : Tape n) (w : Input n) (i : Fin n) :=
  live w xs && !(c.grant w i)

def forbid (c : Terms n) (s : Plan n) (xs : Tape n) := issueTest (file s) (veto c xs)

theorem permitted (s : Plan n) (c : Terms n) (xs : Tape n) (z i : Fin n) :
    (forbid c s xs).guest z i = false ↔
    ∀ w : Input n, handle s w.1 = z → live w xs = true → c.grant w i = true := by
  have h := may_iff (A:=file s) (P:=fun w => veto c xs w i) (z:=z)
  rw [Bool.eq_false_iff]
  constructor
  · intro v w e k
    cases g : c.grant w i with
    | true => rfl
    | false =>
      exact (v (h.mpr ⟨w,e,Bool.and_eq_true_iff.mpr ⟨k,by rw [g]; rfl⟩⟩)).elim
  · intro u m
    obtain ⟨w,k,g⟩ := h.mp m
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
    change (!(c.grant w i)) = true at b
    rw [u w k a] at b
    contradiction

theorem visits (w : Input n) (ts : Tape n) (j : Fin n) :
    j ∈ (check w ts).1 ↔ ∃ xs ys, ts = xs ++ j :: ys ∧ live w xs = true := by
  induction ts with
  | nil =>
    constructor
    · intro e; contradiction
    · rintro ⟨_ | ⟨_,_⟩,_,f,_⟩ <;> contradiction
  | cons i ts ih =>
    constructor
    · intro m
      by_cases u : j = i
      · subst j; exact ⟨[],ts,rfl,rfl⟩
      cases e : bit w i with
      | false =>
        have k : (check w (i :: ts)).1 = [i] := by simp [check,walk,code,e]
        rw [k] at m
        exact (u (List.eq_of_mem_singleton m)).elim
      | true =>
        have k : (check w (i :: ts)).1 = i :: (check w ts).1 := by simp [check,walk,code,e]
        rw [k] at m
        obtain ⟨xs,ys,l,g⟩ := ih.mp ((List.mem_cons.mp m).resolve_left u)
        exact ⟨i :: xs,ys,by rw [l,List.cons_append],Bool.and_eq_true_iff.mpr ⟨e,g⟩⟩
    · rintro ⟨xs,ys,h,l⟩
      cases xs with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj h
        exact List.mem_cons_self
      | cons q xs =>
        obtain ⟨rfl,m⟩ := List.cons.inj h
        have k : bit w i = true ∧ live w xs = true := Bool.and_eq_true_iff.mp l
        have e : (check w (i :: ts)).1 = i :: (check w ts).1 := by simp [check,walk,code,k.1]
        rw [e]
        exact List.mem_cons_of_mem _ (ih.mpr ⟨xs,ys,m,k.2⟩)

def Clear (c : Terms n) (s : Plan n) :=
  ∀ p (xs : Tape n) (i : Fin n) (ys : Tape n), s p = xs ++ i :: ys → (forbid c s xs).guest (handle s p) i = false

theorem clearance (f : Form s) (c : Terms n) :
    Clear c s ↔ ∀ w, ∀ i ∈ tape s w, c.grant w i = true := by
  constructor
  · intro h w i m
    obtain ⟨xs,ys,l,v⟩ := (visits w (s w.1) i).mp m
    exact (permitted _ _ _ _ _).mp (h _ _ _ _ l) w rfl v
  · intro h p xs i ys eq
    apply (permitted _ _ _ _ _).mpr
    intro w k v
    exact h _ _ ((visits _ _ _).mpr ⟨xs,ys,((handle_eq f _ _).mp k).trans eq,v⟩)

attribute [local instance] allowedDec

theorem decision (c : Terms n) (s : Plan n) :
    s ∈ candidates c ↔ Form s ∧ Clear c s ∧
    (∀ w, Within (pay c.price (tape s w)) (c.limit w)) ∧
    ∀ w v k, c.privatePair w v k = true → Hidden s w v k := by
  rw [candidates,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,f,v,h⟩
    exact ⟨f,(clearance f _).mpr fun w => (v w).2,fun w => (v w).1,h⟩
  · rintro ⟨f,g,k,q⟩
    exact ⟨searched f,f,fun w => ⟨k w,(clearance f _).mp g w⟩,q⟩

end Catena.Audit.Geometry
