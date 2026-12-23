import ReviewPrune

/-! Normal form for arbitrary desks. Use one possible all-positive trace
    per handle. The selected list also bounds a real refusal path at
    every position. The argument works without a supplied program. -/
namespace Catena.Audit

variable {n : Nat} {a : Batch n} {d : Desk n}

theorem fill {A B : Type} [DecidableEq A] (empty : B) (f : Fin n → A)
    (r : A → B → Prop) (h : ∀ i, ∃ b, r (f i) b) (xs : Tape n) :
    ∃ t : A → B, ∀ i ∈ xs, r (f i) (t (f i)) := by
  induction xs with
  | nil => exact ⟨fun _ => empty,fun _ k => (List.not_mem_nil k).elim⟩
  | cons i xs ih =>
    obtain ⟨t,g⟩ := ih
    obtain ⟨b,e⟩ := h i
    refine ⟨fun a => if a = f i then b else t a,?_⟩
    intro j m
    dsimp only
    split
    · rename_i u; rw [u]; exact e
    · rename_i u
      exact g _ ((List.mem_cons.mp m).resolve_left fun k => u (congrArg f k))

def Positive (d : Desk n) (t : d.Handle → Tape n) :=
  ∀ p, d.run (p,true) (t (d.give p)) true

theorem select (h : Correct a d) : ∃ t, Positive d t := by
  letI := d.eq
  let r (z : d.Handle) (xs : Tape n) := ∀ p, d.give p = z → d.run (p,true) xs true
  have all (i : Fin n) : ∃ xs, r (d.give i) xs := by
    obtain ⟨xs,y,k⟩ := d.returns (i,true)
    have g : y = true := reply h k
    subst y
    exact ⟨xs,fun _ e => d.replay k e.symm (fun _ _ => rfl)⟩
  obtain ⟨t,b⟩ := fill [] d.give r all (List.finRange n)
  exact ⟨t,fun p => b p (List.mem_finRange p) p rfl⟩

def possible (d : Desk n) (z : d.Handle) (j : Fin n) :=
  letI := d.eq
  decide (z = d.give j)

theorem possible_iff (z : d.Handle) (j : Fin n) :
    possible d z j = true ↔ z = d.give j := by
  letI := d.eq
  exact decide_eq_true_iff

def normal (d : Desk n) (t : d.Handle → Tape n) : Plan n :=
  fun p => prune (possible d (d.give p)) (t (d.give p))

variable {t : d.Handle → Tape n}

theorem support (h : Correct a d) (z : Positive d t) (p q : Fin n) :
    q ∈ normal d t p ↔ d.give p = d.give q := by
  rw [normal,retained,possible_iff]
  exact ⟨And.left,fun e => ⟨e,needed h (z p) e⟩⟩

theorem same (h : Correct a d) (z : Positive d t) (p q : Fin n) :
    normal d t p = normal d t q ↔ d.give p = d.give q := by
  refine ⟨fun e => (support h z p q).mp (e.symm ▸ (support h z q q).mpr rfl),?_⟩
  intro e
  simp only [normal,e]

theorem formed (h : Correct a d) (z : Positive d t) : Form (normal d t) :=
  ⟨fun p q => (support h z p q).trans (same h z p q).symm,fun _ => unique _ _⟩

def tape (s : Plan n) (w : Input n) := (check w (s w.1)).1

theorem extracts (h : Correct a d) (z : Positive d t) (w : Input n) :
    ∃ xs y, d.run w xs y ∧ (tape (normal d t) w).Sublist xs := by
  rcases w with ⟨p,b⟩
  cases b
  · obtain ⟨xs,ys,e,f⟩ := first (needed h (z p) (q:=p) rfl)
    have a := z p
    rw [e] at a
    have k : Agree (p,true) (p,false) xs := by
      intro i m
      have ne : p ≠ i := fun u => f (u.symm ▸ m)
      simp [bit,ne]
    obtain ⟨zs,l,r⟩ := d.resume (v:=(p,false)) a rfl k
    refine ⟨_,_,r,?_⟩
    simp only [tape,normal,e]
    exact shorter_failure _ _ _ ((possible_iff _ _).mpr rfl) f
  · refine ⟨_,_,z p,?_⟩
    rw [tape,yes]
    exact pruned _ _

/-- Same view for the reviewer and no more checks in any budget cell.
    A nondeterministic competitor is measured by its worst executions. -/
structure Refines (s : Plan n) (d : Desk n) : Prop where
  form : Form s
  handle : ∀ p q, s p = s q ↔ d.give p = d.give q
  privacy : ∀ w v, Hides (compile s) w v ↔ Hides d w v
  cost : ∀ w, ∃ xs y, d.run w xs y ∧ (tape s w).Sublist xs

theorem reduction (h : Correct a d) : ∃ s, Refines s d := by
  obtain ⟨t,z⟩ := select h
  have f := formed h z
  refine ⟨_,f,same h z,?_,extracts h z⟩
  intro w v
  rw [privacy_law (authorized a f),privacy_law h]
  exact and_congr ((handle_eq f _ _).trans (same h z _ _)) Iff.rfl

end Catena.Audit
