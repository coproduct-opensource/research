import Passages

/-! A producer proposes evidence. A different procedure checks
    each row against the supplied graph and time-indexed facts. -/
namespace Catena.Federation

variable {E : Type}
section
variable [DecidableEq E]

inductive Evidence (E : Type) where
  | path (edges : List E)
  | cut (stopped : List E)

def Evidence.yes : Evidence E → Bool
  | .path _ => true
  | .cut _ => false

def findLive (v : E → Bool) (ps : List (List E)) := ps.find? fun p => p.all v

def certify (a : Flow E) (v : E → Bool) :=
  match findLive v a.routes with
  | some p => Evidence.path p
  | none => Evidence.cut (draw v a.routes)

def check (a : Flow E) (v : E → Bool) : Evidence E → Bool
  | .path p => decide (p ∈ a.routes) && p.all v
  | .cut es => (es.all fun e => !(v e)) &&
      a.routes.all fun p => p.any fun e => decide (e ∈ es)

theorem accepts_path {a : Flow E} {v : E → Bool} {p : List E} :
    check a v (.path p) = true ↔ p ∈ a.routes ∧ Live v p := by
  simp [check,Live]

theorem accepts_cut {a : Flow E} {v : E → Bool} {es : List E} :
    check a v (.cut es) = true ↔ Cut v a.routes es := by
  simp [check,Cut]

theorem reliable {a : Flow E} {v : E → Bool} {c : Evidence E}
    (h : check a v c = true) : c.yes = true ↔ a.Allows v := by
  cases c with
  | path p =>
    exact ⟨fun _ => (closure a v).mpr ⟨p,accepts_path.mp h⟩,fun _ => rfl⟩
  | cut es =>
    exact ⟨fun e => False.elim (Bool.noConfusion e),
      fun w => False.elim (blocked (accepts_cut.mp h) ((closure a v).mp w))⟩

theorem evidence (a : Flow E) (v : E → Bool) :
    check a v (certify a v) = true := by
  unfold certify findLive
  split
  · rename_i e
    exact accepts_path.mpr ⟨List.mem_of_find?_eq_some e,
      List.all_eq_true.mp (List.find?_some (p:=fun p : List E => p.all v) e)⟩
  · rename_i e
    apply accepts_cut.mpr
    apply draw_cut
    rintro ⟨p,m,s⟩
    have w : (a.routes.find? fun p => p.all v).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨p,m,List.all_eq_true.mpr s⟩
    rw [e] at w
    contradiction

end

/-- Invalidate a saved path exactly when a withdrawn edge was
    used. The right itself may persist via another route. -/
def withdraw (v drop : E → Bool) (i : E) := v i && !(drop i)

theorem invalidate {v : E → Bool} {p : List E} (h : Live v p) (drop : E → Bool) :
    Live (withdraw v drop) p ↔ ∀ i ∈ p, drop i = false := by
  simp [Live,withdraw]
  exact ⟨fun k i m => (k i m).2,fun k i m => ⟨h i m,k i m⟩⟩

theorem loses {a : Flow E} {v : E → Bool} (drop : E → Bool) :
    ¬ a.Allows (withdraw v drop) ↔
      ∀ p ∈ a.routes, Live v p → ∃ i ∈ p, drop i = true := by
  constructor
  · intro n p m s
    obtain ⟨es,c⟩ := (cut_iff _ _).mp n
    obtain ⟨i,h,j⟩ := c.2 p m
    have e := c.1 i j
    exact ⟨i,h,by simpa [withdraw,s i h] using e⟩
  · intro h w
    obtain ⟨p,m,s⟩ := (closure _ _).mp w
    have k : Live v p := fun i u => (Bool.and_eq_true_iff.mp (s i u)).1
    obtain ⟨i,u,e⟩ := h p m k
    exact Bool.noConfusion (((invalidate k drop).mp s i u).symm.trans e)

end Catena.Federation
