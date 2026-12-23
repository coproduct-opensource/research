import MarkSites

/-! Finite search, including a dependent product with empty factors.
No choice of an arbitrary element in a possibly empty fibre is needed. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

structure Scan (T : Type) where
  list : List T
  contains : ∀ x, x ∈ list

def scan (A : Catalogue) : Scan A.val := ⟨A.values,A.member⟩

variable {X Y : Type}

def every (s : Scan X) (p : X → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  if e : s.list.all (fun x => decide (p x)) then
    .isTrue fun x => of_decide_eq_true (List.all_eq_true.mp e x (s.contains x))
  else
    .isFalse fun h => e (List.all_eq_true.mpr fun x _ => decide_eq_true (h x))

def image (s : Scan X) (f : X → Y) (h : ∀ y, ∃ x, f x = y) : Scan Y where
  list := s.list.map f
  contains y := by
    obtain ⟨x,rfl⟩ := h y
    exact List.mem_map.mpr ⟨x,s.contains x,rfl⟩

def select (s : Scan X) (p : X → Prop) [DecidablePred p] : Scan {x // p x} where
  list := (s.list.filter fun x => decide (p x)).attach.map fun x =>
    ⟨x.val,of_decide_eq_true (List.mem_filter (p:=fun i => decide (p i)) |>.mp x.property).2⟩
  contains x := by
    let v : {y // y ∈ s.list.filter fun x => decide (p x)} :=
      ⟨x.val, List.mem_filter.mpr ⟨s.contains _,decide_eq_true x.property⟩⟩
    exact List.mem_map.mpr ⟨v,List.mem_attach _ _,rfl⟩

def choose (s : Scan X) (h : Nonempty X) : X :=
  s.list.head (by
    obtain ⟨x⟩ := h
    intro e
    exact List.not_mem_nil (e ▸ s.contains x))

variable {A : Catalogue} {T : A.val → Type}

def fill (s : ∀ i, Scan (T i)) (d : ∀ i, T i) : List A.val → List (∀ i, T i)
  | [] => [d]
  | i::xs => (fill s d xs).flatMap fun f =>
      (s i).list.map fun x j => if e : i = j then e ▸ x else f j

theorem filled (s : ∀ i, Scan (T i)) (d f : ∀ i, T i) (xs : List A.val) :
    ∃ g ∈ fill s d xs, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨d,.head _,fun _ e => False.elim (List.not_mem_nil e)⟩
  | cons i xs ih =>
    obtain ⟨g,m,h⟩ := ih
    exact ⟨_,List.mem_flatMap.mpr ⟨g,m,List.mem_map.mpr ⟨f i,(s i).contains _,rfl⟩⟩,
      fun j e => by
        split
        · subst j; rfl
        · exact h j ((List.mem_cons.mp e).resolve_left (Ne.symm (by assumption)))⟩

def scanPi (A : Catalogue) {U : A.val → Type} (s : ∀ i, Scan (U i)) :
    Scan (∀ i, U i) :=
  letI := every (scan A) (fun i => (s i).list ≠ [])
  if h : ∀ i, (s i).list ≠ [] then
    let d := fun i => (s i).list.head (h i)
    { list := fill s d A.values
      contains := fun f => by
        obtain ⟨g,m,w⟩ := filled s d f A.values
        exact (funext fun i => w i (A.member i)) ▸ m }
  else
    ⟨[],fun f => False.elim (h (fun i e => List.not_mem_nil (e ▸ (s i).contains (f i))))⟩

end Catena.Marks
