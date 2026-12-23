import ForeignTest

/-! Observation rules for a completed serial audit. A handle depends only
    on the position. No hidden status, role vector or prefix oracle is
    available. A response may be nondeterministic. -/
namespace Catena.Audit

abbrev Tape (n : Nat) := List (Fin n)

variable {n : Nat}

/-- Use equality directly, avoiding the default total order on indices. -/
def present {X : Type} [DecidableEq X] (p : X) (xs : List X) :=
  xs.any fun i => decide (i = p)

theorem present_iff {X : Type} [DecidableEq X] {p : X} {xs : List X} :
    present p xs = true ↔ p ∈ xs := by simp [present]

def occurs {X : Type} [DecidableEq X] (p : X) (xs : List X) : Decidable (p ∈ xs) :=
  decidable_of_iff (present p xs = true) present_iff

def Agree (w v : Input n) (xs : Tape n) :=
  ∀ i ∈ xs, bit w i = bit v i

structure Desk (n : Nat) where
  Handle : Type
  eq : DecidableEq Handle
  give : Fin n → Handle
  run : Input n → Tape n → Bool → Prop
  returns : ∀ w, ∃ xs y, run w xs y
  replay : ∀ {w v xs y}, run w xs y → give w.1 = give v.1 →
    Agree w v xs → run v xs y
  resume : ∀ {w v xs j ys y}, run w (xs ++ j :: ys) y → give w.1 = give v.1 →
    Agree w v xs → ∃ zs b, run v (xs ++ j :: zs) b

/-- Service requirement stated against all four routes on every row. -/
def Correct (a : Batch n) (d : Desk n) :=
  ∀ {w xs y}, d.run w xs y → (y = true ↔ Good a w)

/-- Public view includes the handle, every observation, the answer
    and the set of possible completed logs. The contract prices a
    tape deterministically. Timing beyond this tariff is out of scope. -/
def Hides (d : Desk n) (w v : Input n) :=
  d.give w.1 = d.give v.1 ∧ (∀ xs y, d.run w xs y ↔ d.run v xs y) ∧
    ∀ xs y, d.run w xs y → Agree w v xs

variable {a : Batch n} {d : Desk n} {p q : Fin n} {xs : Tape n} {y : Bool}

theorem reply (h : Correct a d) {w : Input n} (r : d.run w xs y) : y = w.2 :=
  Bool.eq_iff_iff.mpr ((h r).trans (good_iff a w))

theorem needed (h : Correct a d) (r : d.run (p,true) xs y)
    (e : d.give p = d.give q) : q ∈ xs := by
  letI := occurs q xs
  by_cases miss : q ∈ xs
  · exact miss
  have m : Agree (p,true) (q,false) xs := by
    intro i hx
    have ne : q ≠ i := fun k => miss (k.symm ▸ hx)
    simp [bit,ne]
  have b := d.replay r e m
  exact Bool.noConfusion ((reply h r).symm.trans (reply h b))

theorem located (h : Correct a d) (r : d.run (p,false) xs y) : p ∈ xs := by
  letI := occurs p xs
  by_cases miss : p ∈ xs
  · exact miss
  have m : Agree (p,false) (p,true) xs := by
    intro i hx
    have ne : p ≠ i := fun k => miss (k.symm ▸ hx)
    simp [bit,ne]
  exact Bool.noConfusion ((reply h r).symm.trans (reply h (d.replay (v:=(p,true)) r rfl m)))

/-- On refusal the issuing position is forced by one public reply,
    even when the initial report was constant. -/
theorem forced_view (h : Correct a d) {w v : Input n} (e : Hides d w v) :
    d.give w.1 = d.give v.1 ∧ w.2 = v.2 ∧ (w.2 = true ∨ w.1 = v.1) := by
  obtain ⟨x,y,r⟩ := d.returns w
  have f := (reply h r).symm.trans (reply h ((e.2.1 x y).mp r))
  refine ⟨e.1,f,?_⟩
  rcases w with ⟨p,b⟩
  rcases v with ⟨q,c⟩
  change b = c at f
  subst c
  cases b
  · have k := e.2.2 x y r _ (located h r)
    simp [bit] at k
    exact .inr k.symm
  · exact .inl rfl

theorem quiet_success
    (e : d.give p = d.give q) :
    Hides d (p,true) (q,true) := by
  have m (i j : Fin n) (xs : Tape n) : Agree (i,true) (j,true) xs :=
    fun _ _ => rfl
  exact ⟨e,fun xs _ => ⟨fun k => d.replay k e (m _ _ xs),
    fun k => d.replay k e.symm (m _ _ xs)⟩,fun _ _ _ => m _ _ _⟩

theorem privacy_law (h : Correct a d) (w v : Input n) :
    Hides d w v ↔
    d.give w.1 = d.give v.1 ∧ w.2 = v.2 ∧ (w.2 = true ∨ w.1 = v.1) := by
  refine ⟨forced_view h,?_⟩
  rcases w with ⟨p,b⟩
  rcases v with ⟨q,c⟩
  rintro ⟨e,f,k⟩
  change b = c at f
  subst c
  rcases k with k|k
  · change b = true at k
    subst b
    exact quiet_success e
  · change p = q at k
    subst q
    exact ⟨rfl,fun _ _ => Iff.rfl,fun _ _ _ _ _ => rfl⟩

end Catena.Audit
