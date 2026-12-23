import Passages

/-! Interpret a crossing before applying its access rule.
    A mismatch is witnessed by one source context. -/
namespace Catena.Federation

structure Crossing (X Y S : Type) where
  send : X → Y
  source : X → S
  receive : Y → S

variable {X Y Z S : Type}

def Coherent (c : Crossing X Y S) := ∀ x, c.receive (c.send x) = c.source x

def compare [DecidableEq S] (c : Crossing X Y S) (xs : List X) :=
  xs.find? fun x => decide (c.receive (c.send x) ≠ c.source x)

theorem agrees [DecidableEq S] {xs : List X} (all : ∀ x, x ∈ xs)
    (c : Crossing X Y S) : compare c xs = none ↔ Coherent c := by
  simp [compare,List.find?_eq_none,Coherent,all]

theorem disagreement [DecidableEq S] {xs : List X} {c : Crossing X Y S} {x : X}
    (e : compare c xs = some x) : c.receive (c.send x) ≠ c.source x :=
  of_decide_eq_true (List.find?_some
    (p:=fun u => decide (c.receive (c.send u) ≠ c.source u)) e)

def Crossing.follow (f : Crossing X Y S) (g : Crossing Y Z S) : Crossing X Z S :=
  ⟨g.send ∘ f.send,f.source,g.receive⟩

theorem coherent_path {f : Crossing X Y S} {g : Crossing Y Z S}
    (a : Coherent f) (b : Coherent g) (same : f.receive = g.source) :
    Coherent (f.follow g) := fun x =>
  (b _).trans ((congrFun same.symm _).trans (a x))

def flip : Crossing Bool Bool Bool := ⟨not,id,id⟩

theorem end_to_end_only : Coherent (flip.follow flip) ∧ ¬Coherent flip :=
  ⟨fun x => by cases x <;> rfl,fun h => Bool.noConfusion (h true)⟩

/-- If a local decision uses only the available view, equal views
    with different answers are an obstruction, for any decision
    procedure, including a nondeterministic one. -/
structure Decision (view : X → Y) (policy : X → S) where
  may : Y → S → Prop
  returns : ∀ x, ∃ s, may (view x) s
  correct : ∀ x s, may (view x) s → policy x = s

def ConstantOn (view : X → Y) (policy : X → S) :=
  ∀ x y, view x = view y → policy x = policy y

theorem local_limit (view : X → Y) (policy : X → S) :
    Nonempty (Decision view policy) ↔ ConstantOn view policy := by
  constructor
  · rintro ⟨d⟩ x y e
    obtain ⟨s,m⟩ := d.returns x
    exact (d.correct x s m).trans (d.correct y s (e ▸ m)).symm
  · intro h
    exact ⟨fun y s => ∃ x, view x = y ∧ policy x = s,
      fun x => ⟨policy x,x,rfl,rfl⟩,fun x s ⟨y,e,q⟩ => (h x y e.symm).trans q⟩

def cycle (x : Bool) : Bool × Bool × Bool := (x,x,x)

theorem cycle_clear :
    Nonempty (Decision (fun x => (cycle x).1) id) ∧
    Nonempty (Decision (fun x => (cycle x).2.1) id) ∧
    Nonempty (Decision (fun x => (cycle x).2.2) id) :=
  ⟨(local_limit _ _).mpr (fun _ _ e => e),(local_limit _ _).mpr (fun _ _ e => e),
    (local_limit _ _).mpr (fun _ _ e => e)⟩

end Catena.Federation
