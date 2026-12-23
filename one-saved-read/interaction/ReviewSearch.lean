import ReviewWords

/-! An executable membership and dominance test on programs.
    The comparison theorem ranges over arbitrary desks. -/
namespace Catena.Audit

variable {n : Nat} {a : Batch n} {s t : Plan n} {c : Terms n}

@[instance_reducible] def inputDec (p : Input n → Prop) [DecidablePred p] : Decidable (∀ w, p w) :=
  decidable_of_iff (∀ i b, p (i,b)) ⟨fun f w => f w.1 w.2,fun f i b => f (i,b)⟩

@[instance_reducible] def readerDec (p : Reader → Prop) [DecidablePred p] : Decidable (∀ k, p k) :=
  decidable_of_iff (p .dispatch ∧ p .review ∧ p .client)
    ⟨fun ⟨x,y,z⟩ k => by cases k <;> assumption,fun f => ⟨f _,f _,f _⟩⟩

attribute [local instance] inputDec readerDec

@[instance_reducible] def formDec (s : Plan n) : Decidable (Form s) :=
  letI _slot (j : Fin n) (xs : Tape n) := occurs j xs
  decidable_of_iff ((∀ p q, q ∈ s p ↔ s p = s q) ∧ ∀ p, (s p).Nodup)
    ⟨fun ⟨x,y⟩ => ⟨x,y⟩,fun f => ⟨f.exactClass,f.once⟩⟩

def Hidden (s : Plan n) (w v : Input n) : Reader → Prop
  | .dispatch => s w.1 = s v.1
  | .review => s w.1 = s v.1 ∧ w.2 = v.2 ∧ (w.2 = true ∨ w.1 = v.1)
  | .client => w.2 = v.2

@[instance_reducible] def hiddenDec (s : Plan n) (w v : Input n) (k : Reader) : Decidable (Hidden s w v k) :=
  match k with
  | .dispatch => inferInstanceAs (Decidable (s w.1 = s v.1))
  | .review => inferInstanceAs
    (Decidable (s w.1 = s v.1 ∧ w.2 = v.2 ∧ (w.2 = true ∨ w.1 = v.1)))
  | .client => inferInstanceAs (Decidable (w.2 = v.2))

theorem hidden_iff (h : Form s) (w v : Input n) (k : Reader) :
    Hidden s w v k ↔ Secret (compile s) w v k := by
  cases k
  · exact (handle_eq h _ _).symm
  · exact (and_congr (handle_eq h _ _).symm Iff.rfl).trans
      (privacy_law (authorized (plain n) h) w v).symm
  · exact (client (authorized (plain n) h) w v).symm

@[instance_reducible] def withinDec (x y : Bill) : Decidable (Within x y) := by unfold Within; infer_instance

attribute [local instance] withinDec formDec hiddenDec

def Allowed (c : Terms n) (s : Plan n) :=
  Form s ∧ (∀ w, Covers c w (tape s w)) ∧
  ∀ w v k, c.privatePair w v k = true → Hidden s w v k

@[instance_reducible] def allowedDec (c : Terms n) (s : Plan n) : Decidable (Allowed c s) := by
  letI _slot (j : Fin n) (xs : Tape n) := occurs j xs
  unfold Allowed Covers
  infer_instance

def Better (price : Price n) (s t : Plan n) :=
  (∀ w v k, Hidden t w v k → Hidden s w v k) ∧
  ∀ w, Within (pay price (tape s w)) (pay price (tape t w))

@[instance_reducible] def betterDec (price : Price n) (s t : Plan n) : Decidable (Better price s t) := by
  unfold Better
  infer_instance

attribute [local instance] allowedDec betterDec

def candidates (c : Terms n) := (tables (List.finRange n)).filter fun s => decide (Allowed c s)

theorem admission (a : Batch n) :
    s ∈ candidates c ↔ Form s ∧ Meets a c (compile s) := by
  rw [candidates,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,f,g,k⟩
    refine ⟨f,authorized a f,?_,fun w v j e => (hidden_iff f _ _ _).mp (k w v j e)⟩
    intro w xs y r
    exact (least f r) ▸ g w
  · rintro ⟨f,_,k,u⟩
    exact ⟨searched f,f,fun w => k (attain f w),fun w v j e =>
      (hidden_iff f _ _ _).mpr (u w v j e)⟩

theorem comparison {price : Price n} (f : Form s) (g : Form t) :
    Better price s t ↔ AtMost price (compile s) (compile t) := by
  constructor
  · rintro ⟨m,k⟩
    refine ⟨fun e => (hidden_iff f _ _ _).mp (m _ _ _ ((hidden_iff g _ _ _).mpr e)),?_⟩
    intro w xs y r
    exact ⟨_,_,attain g w,(least f r) ▸ k w⟩
  · rintro ⟨m,k⟩
    refine ⟨fun _ _ _ e => (hidden_iff f _ _ _).mpr (m ((hidden_iff g _ _ _).mp e)),?_⟩
    intro w
    obtain ⟨_,_,r,u⟩ := k (attain f w)
    exact (least g r).symm ▸ u

theorem possible_exactly (a : Batch n) (c : Terms n) :
    (∃ d, Meets a c d) ↔ (candidates c).isEmpty = false := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨s,r⟩ := reduction h.1
    have m := (admission a).mpr ⟨r.form,(improve h r).1⟩
    cases t : candidates c with
    | nil => rw [t] at m; contradiction
    | cons => rfl
  · intro h
    cases t : candidates c with
    | nil => rw [t] at h; contradiction
    | cons s _ =>
      exact ⟨_,((admission a).mp (show s ∈ candidates c by rw [t]; exact .head _)).2⟩

end Catena.Audit
