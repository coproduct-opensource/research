import ReviewOrder

/-! Every admitted table is Pareto optimal even against outside
    implementations. Distinct tables certify a conflict over promises. -/
namespace Catena.Audit

variable {n : Nat} {a : Batch n} {c : Terms n} {s t : Plan n} {d : Desk n}

def Optimal (a : Batch n) (c : Terms n) (d : Desk n) :=
  Meets a c d ∧ ∀ e, Meets a c e → AtMost c.price e d → AtMost c.price d e

def Greatest (a : Batch n) (c : Terms n) (d : Desk n) :=
  Meets a c d ∧ ∀ e, Meets a c e → AtMost c.price d e

theorem complete (h : Meets a c d) :
    ∃ s ∈ candidates c, Refines s d ∧ AtMost c.price (compile s) d := by
  obtain ⟨u,r⟩ := reduction h.1
  obtain ⟨g,k⟩ := improve h r
  exact ⟨u,(admission a).mpr ⟨r.form,g⟩,r,k⟩

theorem identical (u : s ∈ candidates c) (v : t ∈ candidates c)
    (k : AtMost c.price (compile s) (compile t)) : s = t := by
  have f := ((admission (plain n)).mp u).1
  have g := ((admission (plain n)).mp v).1
  exact antichain f g ((comparison f g).mpr k)

theorem optimal (a : Batch n) (u : s ∈ candidates c) :
    Optimal a c (compile s) := by
  refine ⟨((admission a).mp u).2,?_⟩
  intro e m k
  obtain ⟨t,v,_,r⟩ := complete m
  exact identical v u (trans r k) ▸ r

theorem frontier (a : Batch n) (c : Terms n) :
    (∀ d, Meets a c d → ∃ s ∈ candidates c,
      Refines s d ∧ AtMost c.price (compile s) d) ∧
    (∀ s ∈ candidates c, Optimal a c (compile s)) ∧
    (∀ s ∈ candidates c, ∀ t ∈ candidates c,
      AtMost c.price (compile s) (compile t) → s = t) :=
  ⟨fun _ m => complete m,fun _ u => optimal a u,fun _ u _ v => identical u v⟩

theorem exclusive (u : s ∈ candidates c) (v : t ∈ candidates c) (x : s ≠ t) :
    ¬ ∃ d, Meets a c d ∧ AtMost c.price d (compile s) ∧ AtMost c.price d (compile t) := by
  rintro ⟨d,h,i,j⟩
  obtain ⟨_,k,_,r⟩ := complete h
  exact x ((identical k u (trans r i)).symm.trans (identical k v (trans r j)))

theorem singleton (a : Batch n) (u : s ∈ candidates c)
    (m : ∀ t ∈ candidates c, s = t) : Greatest a c (compile s) := by
  refine ⟨((admission a).mp u).2,?_⟩
  intro e h
  obtain ⟨t,v,_,k⟩ := complete h
  exact (m t v).symm ▸ k

theorem threshold (a : Batch n) (c : Terms n) :
    (∃ d, Greatest a c d) ↔ ∃ s ∈ candidates c, ∀ t ∈ candidates c, s = t := by
  constructor
  · rintro ⟨d,h,k⟩
    obtain ⟨u,i,_,r⟩ := complete h
    exact ⟨u,i,fun _ j => identical i j (trans r (k _ ((admission a).mp j).2))⟩
  · rintro ⟨_,u,m⟩
    exact ⟨_,singleton a u m⟩

inductive Result (n : Nat) where
  | blocked
  | one (s : Plan n)
  | conflict (s t : Plan n)

def classify : List (Plan n) → Result n
  | [] => .blocked
  | s :: ss =>
      match ss.find? (fun t => !(decide (∀ p, s p = t p))) with
      | none => .one s
      | some t => .conflict s t

def solve (c : Terms n) := classify (candidates c)

def Certified (a : Batch n) (c : Terms n) : Result n → Prop
  | .blocked => ¬ ∃ d, Meets a c d
  | .one s => s ∈ candidates c ∧ Greatest a c (compile s)
  | .conflict s t =>
    s ∈ candidates c ∧ t ∈ candidates c ∧ s ≠ t ∧
    (¬ ∃ d, Meets a c d ∧ AtMost c.price d (compile s) ∧ AtMost c.price d (compile t)) ∧
    ¬ ∃ d, Greatest a c d

theorem solver (a : Batch n) (c : Terms n) : Certified a c (solve c) := by
  unfold solve
  cases m : candidates c with
  | nil =>
    intro r
    have ne := (possible_exactly _ _).mp r
    rw [m] at ne
    contradiction
  | cons s ss =>
    have u : s ∈ candidates c := by rw [m]; exact List.mem_cons_self
    rw [classify]
    split
    · rename_i no
      refine ⟨u,singleton a u ?_⟩
      intro t k
      rw [m] at k
      rcases List.mem_cons.mp k with e|e
      · exact e.symm
      · have y := List.find?_eq_none.mp no t e
        apply funext
        apply of_decide_eq_true
        change ¬ (!decide (∀ i, s i = t i)) = true at y
        cases z : decide (∀ i, s i = t i)
        · rw [z] at y; exact (y rfl).elim
        · rfl
    · rename_i t yes
      have v : t ∈ candidates c := by
        rw [m]
        exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some yes)
      have z := List.find?_some yes
      have x : s ≠ t := by
        intro g
        subst t
        have one : (decide (∀ i, s i = s i)) = true := decide_eq_true (fun _ => rfl)
        change (!decide (∀ i, s i = s i)) = true at z
        rw [one] at z
        contradiction
      refine ⟨u,v,x,exclusive u v x,?_⟩
      intro h
      obtain ⟨_,_,y⟩ := (threshold a c).mp h
      exact x ((y _ u).symm.trans (y _ v))

end Catena.Audit
