import ControlFront

/-! A paid audit of the five-desk service. Two installations have the same
    role interpretation, fee and response time. A reviewer has a handle
    for a batch and sees only whether a queried row passed all four tests. -/
namespace Catena.Audit

open Federation

def right := direct false true true
def other := { right with upstream := false, consumer := true }

theorem indistinct :
    Consistent right ∧ Consistent other ∧ work right = 20 ∧
    work other = 20 ∧ rounds right = 4 ∧ rounds other = 4 ∧
    Exact right ∧ ¬ Exact other := by
  exact ⟨(meaning _).mpr rfl,(meaning _).mpr rfl,rfl,rfl,rfl,rfl,install rfl,
    fun e => Bool.noConfusion (e cy (fun _ => rfl) .header)⟩

theorem domestic (r : Row) (h : localScope r = true) (b : Branch) :
    grants other r b = grants right r b := by
  cases b
  · rfl
  · rfl
  · simp [grants,gates,openAt,right,other,direct,proxyMeaning,h]
  · rfl

def passed (s : Settings) (r : Row) :=
  branches.all fun b => decide (grants s r b = reference r b)

theorem passed_iff (s : Settings) (r : Row) :
    passed s r = true ↔ ∀ b, grants s r b = reference r b := by
  simp only [passed,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h b => h b (by cases b <;> decide),fun h b _ => h b⟩

/-- The private batch can have any domestic histories without a new
    writer. There is one designated foreign request at tick three. -/
structure Batch (n : Nat) where
  item : Fin n → Row
  same : ∀ i, localScope (item i) = true
  falls : ∀ i, Falling (item i)

abbrev Input (n : Nat) := Fin n × Bool

variable {n : Nat}

def plain (n : Nat) : Batch n := ⟨fun _ => gus,fun _ => rfl,fun _ _ => rfl⟩

def service (w : Input n) := if w.2 then right else other

def row (a : Batch n) (w : Input n) (j : Fin n) :=
  if w.1 = j then cy else a.item j

def cell (a : Batch n) (w : Input n) (j : Fin n) :=
  passed (service w) (row a w j)

def Good (a : Batch n) (w : Input n) :=
  ∀ j b, grants (service w) (row a w j) b = reference (row a w j) b

/-- A response law derived from the operational tests. -/
def bit (w : Input n) (j : Fin n) := w.2 || decide (w.1 ≠ j)

theorem bit_law (a : Batch n) (w : Input n) (j : Fin n) : cell a w j = bit w j := by
  rcases w with ⟨p,u⟩
  have d := indistinct.2.2.2.2.2.2.1
  by_cases k : p = j
  · subst j; cases u <;> simp [cell,row,bit,service] <;> rfl
  have y : passed right (a.item j) = true := (passed_iff _ _).mpr (d _ (a.falls j))
  have z : passed other (a.item j) = true := (passed_iff _ _).mpr fun b =>
    (domestic _ (a.same j) b).trans (d _ (a.falls j) b)
  cases u <;> simp [cell,row,bit,service,k,y,z]

theorem good_iff (a : Batch n) (w : Input n) : Good a w ↔ w.2 = true := by
  constructor
  · intro g
    have v : cell a w w.1 = true := (passed_iff _ _).mpr (g _)
    simpa [bit_law,bit] using v
  · intro g j
    apply (passed_iff _ _).mp
    change cell a w j = true
    simp [bit_law,bit,g]

theorem certified (a : Batch n) (w : Input n) : Good a w ↔ Exact (service w) := by
  rw [good_iff]
  cases w with
  | mk p u =>
    cases u
    · exact ⟨fun h => Bool.noConfusion h,fun h => (indistinct.2.2.2.2.2.2.2 h).elim⟩
    · exact ⟨fun _ => indistinct.2.2.2.2.2.2.1,fun _ => rfl⟩

end Catena.Audit
