import ReviewTree

/-! An ordered partition. The handle is a single slot. All clients share
    a static table. Stop on the first refusal, even if work remains. -/
namespace Catena.Audit

abbrev Plan (n : Nat) := Fin n → Tape n

variable {n : Nat} {s : Plan n}

structure Form (s : Plan n) : Prop where
  exactClass : ∀ p q, q ∈ s p ↔ s p = s q
  once : ∀ p, (s p).Nodup

def handle (s : Plan n) (p : Fin n) := (s p).headD p

theorem handle_mem (h : Form s) (p : Fin n) : handle s p ∈ s p := by
  have k := (h.exactClass p p).mpr rfl
  unfold handle
  cases t : s p with
  | nil => rw [t] at k; contradiction
  | cons j js => exact List.mem_cons_self

theorem handle_eq (h : Form s) (p q : Fin n) : handle s p = handle s q ↔ s p = s q := by
  constructor
  · intro m
    have e (j : Fin n) := (h.exactClass _ _).mp (handle_mem h j)
    exact (e p).trans ((congrArg s m).trans (e q).symm)
  · intro v
    have k := (h.exactClass q q).mpr rfl
    unfold handle
    rw [v]
    cases t : s q with
    | nil => rw [t] at k; contradiction
    | cons j js => rfl

def code : Tape n → Tree n
  | [] => .endWith true
  | i :: xs => .ask i fun b => if b then code xs else .endWith false

def issue (s : Plan n) : Player n where
  Handle := Fin n
  eq := inferInstance
  give := handle s
  allow p t := t = code (s p)
  ready _ := ⟨_,rfl⟩

def compile (s : Plan n) : Desk n := play (issue s)

def check (w : Input n) (xs : Tape n) := walk (bit w) (code xs)

theorem compiled (h : Form s) (w : Input n) (xs : Tape n) (b : Bool) :
    (compile s).run w xs b ↔ check w (s w.1) = (xs,b) := by
  have eq := (h.exactClass _ _).mp (handle_mem h w.1)
  change (∃ t, t = code (s (handle s w.1)) ∧ walk (bit w) t = (xs,b)) ↔ _
  rw [← eq]
  exact ⟨fun ⟨_,rfl,v⟩ => v,fun v => ⟨_,rfl,v⟩⟩

theorem yes (p : Fin n) (xs : Tape n) : check (p,true) xs = (xs,true) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (fun r : Tape n × Bool => (i :: r.1,r.2)) ih

theorem no (p : Fin n) (xs ys : Tape n) (m : p ∉ xs) :
    check (p,false) (xs ++ p :: ys) = (xs ++ [p],false) := by
  induction xs with
  | nil => simp [check,code,walk,bit]
  | cons i xs ih =>
    have v : p ≠ i ∧ p ∉ xs := by simpa using m
    have e := ih v.2
    unfold check at *
    simp only [List.cons_append,code,walk,bit,Bool.false_or,decide_eq_true v.1,ite_true]
    simpa [bit,v.1] using congrArg (fun r : Tape n × Bool => (i :: r.1,r.2)) e

theorem first {p : Fin n} {xs : Tape n} (h : p ∈ xs) :
    ∃ ys zs, xs = ys ++ p :: zs ∧ p ∉ ys := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    by_cases v : p = i
    · subst i; exact ⟨[],xs,rfl,List.not_mem_nil⟩
    obtain ⟨ys,zs,f,g⟩ := ih ((List.mem_cons.mp h).resolve_left v)
    exact ⟨i :: ys,zs,by rw [f,List.cons_append],by simp [v,g]⟩

theorem check_answer {w : Input n} {xs : Tape n} (m : w.1 ∈ xs) :
    (check w xs).2 = w.2 := by
  rcases w with ⟨p,b⟩
  cases b
  · obtain ⟨ys,zs,e,f⟩ := first m
    rw [e,no _ _ _ f]
  · rw [yes]

theorem authorized (a : Batch n) (h : Form s) : Correct a (compile s) := by
  intro w xs y r
  have f := check_answer (w:=w) ((h.exactClass w.1 _).mpr rfl)
  rw [(compiled h _ _ _).mp r] at f
  rw [good_iff]
  exact iff_of_eq (congrArg (· = true) f)

end Catena.Audit
