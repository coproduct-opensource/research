import StorageService

/-! An immutable request is held by the custodian. The storage block exposes two data slots in each region. Other fields are separate from both payloads. All indices in this model are word offsets. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite

abbrev Word := UInt32
abbrev Memory := Nat → Word

structure Request where
  generation : Word
  index : Word
  value : Word
  deriving DecidableEq

def name (m : Memory) := m 0
def held (m : Memory) := m 1
def live (m : Memory) := m 2
def extent (m : Memory) := m 3
def shareRight (m : Memory) := m 4
def copyRight (m : Memory) := m 5
def claim (m : Memory) := m 6
def receipt (m : Memory) := m 7

def shared (m : Memory) (i : Fin 2) := m (8+i.val)
def separate (m : Memory) (i : Fin 2) := m (10+i.val)
def log (m : Memory) : Request := ⟨m 12,m 13,m 14⟩

def Valid (m : Memory) (p : Request) :=
  p.generation = name m ∧ held m = 1 ∧ live m = 1 ∧
    (extent m).toNat ≤ 2 ∧ p.index.toNat < (extent m).toNat

def Fresh (m : Memory) := claim m = 0 ∧ receipt m = 0

def Grant (m : Memory) : Route → Prop
  | .refuse => True
  | .share => shareRight m = 1
  | .copy => copyRight m = 1

def Permitted (m : Memory) (p : Request) (q : Route) :=
  q ≠ .refuse ∧ Fresh m ∧ Valid m p ∧ Grant m q

def Eligible (m : Memory) (p : Request) := ∃ q, Permitted m p q

def current (m : Memory) (p : Request) :=
  decide (name m = p.generation) && decide (held m = 1) && decide (live m = 1) &&
    decide (claim m = 0) && decide (receipt m = 0) && decide ((extent m).toNat < 3) &&
    decide (p.index.toNat < (extent m).toNat)

def offer (m : Memory) (p : Request) : Offer :=
  ⟨current m p && decide (shareRight m = 1),current m p && decide (copyRight m = 1)⟩

variable {m : Memory} {p : Request} {q : Route}

theorem current_iff : current m p = true ↔ Fresh m ∧ Valid m p := by
  simp only [current,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ => ⟨⟨d,e⟩,a.symm,b,c,Nat.le_of_lt_succ f,g⟩,
    fun ⟨⟨d,e⟩,a,b,c,f,g⟩ => ⟨⟨⟨⟨⟨⟨a.symm,b⟩,c⟩,d⟩,e⟩,Nat.lt_succ_of_le f⟩,g⟩⟩

theorem offer_iff : perform (offer m p) q = true ↔ Permitted m p q := by
  cases q <;> simp [perform,offer,Permitted,Grant,current_iff,and_assoc]

theorem due : (offer m p).due = true ↔ Eligible m p := by
  rw [Offer.due,Bool.or_eq_true]
  refine ⟨fun h => h.elim (fun e => ⟨.share,offer_iff.mp e⟩)
    (fun e => ⟨.copy,offer_iff.mp e⟩),?_⟩
  rintro ⟨q,h⟩
  have e := offer_iff.mpr h
  cases q
  · contradiction
  · exact .inl e
  · exact .inr e

def code : Route → Word
  | .refuse => 0
  | .share => 1
  | .copy => 2

def parse (x : Word) : Route :=
  if x = 1 then .share else if x = 2 then .copy else .refuse

theorem parses (q : Route) : parse (code q) = q := by cases q <;> rfl

theorem supported (q : Route) : code q ≠ 0 ↔ q ≠ .refuse := by cases q <;> decide

end Catena.Interaction.Storage.Record
