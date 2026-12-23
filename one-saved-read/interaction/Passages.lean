import Init

/-! Paths through jointly required checks and alternative
    routes. An assertion carries the open path. A cut supplies
    a closed edge on every path. The judge does not run a search. -/
namespace Catena.Federation

variable {E : Type}

inductive Flow (E : Type) where
  | edge (i : E)
  | series (a b : Flow E)
  | parallel (a b : Flow E)

def Flow.routes : Flow E → List (List E)
  | .edge i => [[i]]
  | .series a b => a.routes.flatMap fun x => b.routes.map (x ++ ·)
  | .parallel a b => a.routes ++ b.routes

def Flow.Allows (v : E → Bool) : Flow E → Prop
  | .edge i => v i = true
  | .series a b => a.Allows v ∧ b.Allows v
  | .parallel a b => a.Allows v ∨ b.Allows v

def Live (v : E → Bool) (p : List E) := ∀ e ∈ p, v e = true

theorem live_join {p q : List E} {v : E → Bool} :
    Live v (p ++ q) ↔ Live v p ∧ Live v q := by
  constructor
  · intro a
    exact ⟨fun e h => a e (List.mem_append_left _ h),
      fun e h => a e (List.mem_append_right _ h)⟩
  · rintro ⟨a,b⟩ e m
    exact (List.mem_append.mp m).elim (a e) (b e)

theorem closure (a : Flow E) (v : E → Bool) :
    a.Allows v ↔ ∃ p ∈ a.routes, Live v p := by
  induction a with
  | edge i => simp [Flow.Allows,Flow.routes,Live]
  | parallel a b l r =>
    rw [Flow.Allows,l,r,Flow.routes]
    constructor
    · rintro (⟨p,h,s⟩ | ⟨p,h,s⟩)
      · exact ⟨p,List.mem_append_left _ h,s⟩
      · exact ⟨p,List.mem_append_right _ h,s⟩
    · rintro ⟨p,h,s⟩
      rcases List.mem_append.mp h with m|m
      · exact Or.inl ⟨p,m,s⟩
      · exact Or.inr ⟨p,m,s⟩
  | series a b l r =>
    rw [Flow.Allows,l,r,Flow.routes]
    constructor
    · rintro ⟨⟨p,h,s⟩,q,k,t⟩
      exact ⟨p ++ q,List.mem_flatMap.mpr ⟨p,h,List.mem_map.mpr ⟨q,k,rfl⟩⟩,
        live_join.mpr ⟨s,t⟩⟩
    · rintro ⟨u,h,s⟩
      obtain ⟨p,m,k⟩ := List.mem_flatMap.mp h
      obtain ⟨q,n,rfl⟩ := List.mem_map.mp k
      exact ⟨⟨p,m,(live_join.mp s).1⟩,q,n,(live_join.mp s).2⟩

def Cut (v : E → Bool) (ps : List (List E)) (es : List E) :=
  (∀ e ∈ es, v e = false) ∧ ∀ p ∈ ps, ∃ e ∈ p, e ∈ es

theorem blocked {v : E → Bool} {ps : List (List E)} {es : List E}
    (c : Cut v ps es) : ¬ ∃ p ∈ ps, Live v p := by
  rintro ⟨p,h,t⟩
  obtain ⟨e,m,n⟩ := c.2 p h
  exact Bool.noConfusion ((c.1 e n).symm.trans (t e m))

def draw (v : E → Bool) (ps : List (List E)) :=
  ps.flatten.filter fun e => !(v e)

theorem draw_cut {v : E → Bool} {ps : List (List E)}
    (no : ¬ ∃ p ∈ ps, Live v p) : Cut v ps (draw v ps) := by
  refine ⟨fun e k => by simpa using (List.mem_filter.mp k).2,?_⟩
  intro p m
  have k : p.any (fun e => !(v e)) = true := by
    cases h : p.any (fun e => !(v e)) with
    | true => rfl
    | false =>
      apply False.elim
      apply no
      refine ⟨p,m,fun e n => ?_⟩
      cases w : v e
      · exact Bool.noConfusion (h.symm.trans (List.any_eq_true.mpr ⟨e,n,by simp [w]⟩))
      · rfl
  obtain ⟨e,u,b⟩ := List.any_eq_true.mp k
  exact ⟨e,u,List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨p,m,u⟩,b⟩⟩

theorem cut_iff (a : Flow E) (v : E → Bool) :
    ¬ a.Allows v ↔ ∃ es, Cut v a.routes es := by
  rw [closure]
  exact ⟨fun n => ⟨_,draw_cut n⟩,fun ⟨_,c⟩ => blocked c⟩

end Catena.Federation
