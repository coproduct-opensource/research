import PathCheck

/-! Revocation with a common clock. Each dependent check
    has a first closed tick. Other checks can remain open forever. -/
namespace Catena.Federation

variable {E S : Type}

inductive End where
  | atTick (n : Nat)
  | forever
  deriving DecidableEq, Repr

def End.alive (t : Nat) : End → Bool
  | .atTick n => decide (t < n)
  | .forever => true

def End.earlier : End → End → End
  | .atTick i,.atTick j => .atTick (min i j)
  | .forever,e | e,.forever => e

def End.later : End → End → End
  | .atTick i,.atTick j => .atTick (max i j)
  | .forever,_ | _,.forever => .forever

theorem earlier (x y : End) (t : Nat) :
    (x.earlier y).alive t = true ↔ x.alive t = true ∧ y.alive t = true := by
  cases x <;> cases y <;> simp [End.earlier,End.alive,Nat.lt_min]

theorem later (x y : End) (t : Nat) :
    (x.later y).alive t = true ↔ x.alive t = true ∨ y.alive t = true := by
  cases x <;> cases y <;> simp [End.later,End.alive]
  constructor
  · intro k
    rename_i a b
    rcases Nat.lt_or_ge t a with l|l
    · exact Or.inl l
    rcases Nat.lt_or_ge t b with r|r
    · exact Or.inr r
    exact False.elim (Nat.not_lt_of_le (Nat.max_le.mpr ⟨l,r⟩) k)
  · exact fun h => h.elim (fun w => Nat.lt_of_lt_of_le w (Nat.le_max_left _ _))
      fun w => Nat.lt_of_lt_of_le w (Nat.le_max_right _ _)

def firstEnd (duration : E → End) (p : List E) :=
  p.foldr (fun e d => (duration e).earlier d) .forever

def lastEnd (d : S → End) (ss : List S) :=
  ss.foldr (fun s e => (d s).later e) (.atTick 0)

theorem first_open (d : E → End) (p : List E) (t : Nat) :
    (firstEnd d p).alive t = true ↔ Live (fun i => (d i).alive t) p := by
  induction p with
  | nil => simp [firstEnd,Live,End.alive]
  | cons e p h =>
    change ((d e).earlier (firstEnd d p)).alive t = true ↔ _
    rw [earlier,h]
    simp [Live]

theorem last_open (d : S → End) (ss : List S) (t : Nat) :
    (lastEnd d ss).alive t = true ↔ ∃ s ∈ ss, (d s).alive t = true := by
  induction ss with
  | nil => simp [lastEnd,End.alive]
  | cons e ss h =>
    change ((d e).later (lastEnd d ss)).alive t = true ↔ _
    rw [later,h]
    simp

def revoke (a : Flow E) (d : E → End) := lastEnd (firstEnd d) a.routes

theorem max_min (a : Flow E) (d : E → End) (t : Nat) :
    (revoke a d).alive t = true ↔ a.Allows (fun i => (d i).alive t) := by
  rw [revoke,last_open,closure]
  simp only [first_open]

/-- An upper bound on each dependent edge bounds the whole flow,
    even when the actual checks are correlated or fluctuate. -/
theorem latest {d : E → End} {a : Flow E} {v : E → Bool} {t : Nat}
    (c : ∀ i, v i = true → (d i).alive t = true)
    (h : a.Allows v) : (revoke a d).alive t = true := by
  obtain ⟨p,m,l⟩ := (closure _ _).mp h
  exact (max_min _ _ _).mpr ((closure _ _).mpr ⟨p,m,fun i n => c i (l i n)⟩)

/-- If the family of admissible schedules is given jointly, the
    tight bound is obtained by maximizing *after* path evaluation. -/
def worst (a : Flow E) (d : S → E → End) (ss : List S) :=
  lastEnd (fun s => revoke a (d s)) ss

theorem attainable (a : Flow E) (d : S → E → End) (ss : List S) (t : Nat) :
    (worst a d ss).alive t = true ↔
      ∃ s ∈ ss, a.Allows (fun i => (d s i).alive t) := by
  rw [worst,last_open]
  simp only [max_min]

theorem tight {a : Flow E} {d : S → E → End} {ss : List S} {n : Nat}
    (h : worst a d ss = .atTick n) :
    (∀ s ∈ ss, ∀ t, n ≤ t → ¬ a.Allows (fun i => (d s i).alive t)) ∧
    ∀ t, t < n → ∃ s ∈ ss, a.Allows (fun i => (d s i).alive t) := by
  constructor
  · intro s m t limit ok
    have u := (attainable a d ss t).mpr ⟨s,m,ok⟩
    rw [h,End.alive,decide_eq_true_eq] at u
    exact Nat.not_lt_of_le limit u
  · intro t openAt
    apply (attainable _ _ _ _).mp
    rw [h,End.alive,decide_eq_true_eq]
    exact openAt

def tandem := Flow.series (.edge false) (.edge true)

def opposed (s i : Bool) := if s = i then End.atTick 4 else End.atTick 8

theorem correlation :
    worst tandem opposed [false,true] = .atTick 4 ∧
    revoke tandem (fun i => lastEnd (fun s => opposed s i) [false,true]) = .atTick 8 := by
  decide

end Catena.Federation
