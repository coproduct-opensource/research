import EditMachine

/-! Five independent tests on every operational cut, including rejected raw commands. The observer-pair conditions compare the final projections when custody is released. An unfinished call cannot run concurrently with another one. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}
open Access
variable {xs ys : List Access}

/-- No payload access without the owner's permission at the commit. -/
def Authority (m : Memory) (p : Request) (q : Route) (xs : List Access) :=
  xs ≠ [] → Fresh m ∧ Valid m p ∧ q ≠ .refuse ∧ Grant m q

def remaining (m : Memory) : Nat := if claim m = 0 then 1 else 0
def cost (xs : List Access) : Nat := if xs.isEmpty then 0 else 1

def Conserved (m : Memory) (xs : List Access) :=
  cost xs + remaining (applyAll m xs) = remaining m ∧
    (xs ≠ [] → ∀ (p : Request) (r : Route), applyRequest (applyAll m xs) p r = reject)

def Confined (m : Memory) (p : Request) (q : Route) (xs : List Access) :=
  (∀ i, i < 6 ∨ 15 ≤ i → applyAll m xs i = m i) ∧
  (∀ e ∈ xs, touches e → Honors m p q e) ∧
  (∀ n j r, shared m = shared n → originalRelease m p q = originalRelease n j r →
    shared (after m p q) = shared (after n j r)) ∧
  (∀ n j r, separate m = separate n → privateRelease m p q = privateRelease n j r →
    separate (after m p q) = separate (after n j r)) ∧
  ∀ n j, offer m p = offer n j → (applyRequest m p q).answer = (applyRequest n j q).answer

def Protocol (m : Memory) (p : Request) (q : Route) (xs : List Access) :=
  (xs ≠ (applyRequest m p q).events → receipt (applyAll m xs) = 0) ∧
  (Permitted m p q → CorrectData m p q (after m p q)) ∧
  (¬ Permitted m p q → after m p q = m ∧ xs = [])

def Accountable (m : Memory) (p : Request) (q : Route) (xs : List Access) :=
  (Data xs → log (applyAll m xs) = p ∧ claim (applyAll m xs) = code q) ∧
  (Permitted m p q → log (after m p q) = p ∧ claim (after m p q) = code q ∧
    receipt (after m p q) = code q) ∧
  (Fresh m → (receipt (applyAll m xs) ≠ 0 ↔
    Permitted m p q ∧ xs = (applyRequest m p q).events))

structure Secure (m : Memory) (p : Request) (q : Route) (xs : List Access) : Prop where
  authority : Authority m p q xs
  conservation : Conserved m xs
  confinement : Confined m p q xs
  protocol : Protocol m p q xs
  accountability : Accountable m p q xs

theorem conservation (part : Cut m p q xs) : Conserved m xs := by
  refine ⟨?_,blocked_retry part⟩
  cases xs with
  | nil => exact Nat.zero_add _
  | cons e tail =>
    have started := (began part (by simp)).1
    have spent := (charged part (by simp)).2
    simp only [cost,List.isEmpty_cons,Bool.false_eq_true,ite_false,remaining,started.2.1.1,
      ite_true,ite_eq_right spent]

theorem confined (part : Cut m p q xs) : Confined m p q xs := by
  refine ⟨fun _ h => frame h part,?_,fun _ _ _ => original_pair,fun _ _ _ => private_pair,
    fun _ _ h => caller_pair h q⟩
  intro e mem h
  have k : xs ≠ [] := fun eq => List.not_mem_nil (eq ▸ mem)
  obtain ⟨ok,pre⟩ := began part k
  rcases List.mem_append.mp (pre.subset mem) with earlier|last
  · rcases List.mem_append.mp earlier with head|mid
    · exact False.elim (metadata _ _ ⟨e,head,h⟩)
    · exact range_access ok e mid
  · obtain rfl := List.mem_singleton.mp last
    exact False.elim ((by decide : ¬ 8 ≤ 7) h.1)

theorem safe (part : Cut m p q xs) : Secure m p q xs := by
  constructor
  · intro e
    have ok := (began part e).1
    exact ⟨ok.2.1,ok.2.2.1,ok.1,ok.2.2.2⟩
  · exact conservation part
  · exact confined part
  · refine ⟨unfinished part,final_data,fun no => ⟨denied_memory no,?_⟩⟩
    rw [Cut,refused no] at part
    exact List.prefix_nil.mp part
  · exact ⟨fun h => ⟨(journal part h).1,(journal part h).2.1⟩,completed,sealed_iff part⟩

end Catena.Interaction.Storage.Record
