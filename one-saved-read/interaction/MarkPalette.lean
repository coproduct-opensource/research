import MarkLower

/-! A blank and two marks per visible level attain the bound
simultaneously at every level. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {p q i j : Level P}

abbrev floorRows (q : Level P) : Catalogue where
  val := {p : Level P // P.sees p q}
  values := (below q).attach.map fun i => ⟨i.val,(lower _ _).mp i.property⟩
  member t := by
    exact List.mem_map.mpr ⟨⟨t.val,(lower _ _).mpr t.property⟩,List.mem_attach _ _,rfl⟩
  eq := inferInstance

abbrev stamps (q : Level P) : Catalogue where
  val := Option ((floorRows q).val × Bool)
  values := none :: (both (floorRows q) bit).values.map some
  member t := by
    cases t with
    | none => exact .head _
    | some x =>
      exact .tail _ (List.mem_map.mpr ⟨x,(both (floorRows q) bit).member _,rfl⟩)
  eq := inferInstance

def stamp (q p : Level P) (flag : Bool) : (stamps q).val :=
  if h : P.sees p q then some (⟨p,h⟩,flag) else none

def forget (p : Level P) (x : (stamps q).val) : (stamps p).val :=
  match x with
  | none => none
  | some (t,b) => stamp p t.val b

theorem forgetting (h : P.sees i j) (p : Level P) (flag : Bool) :
    forget i (stamp j p flag) = stamp i p flag := by
  by_cases k : P.sees p j
  · simp [stamp,k,forget]
  · have m : ¬ P.sees p i := fun u => k (P.chain u h)
    simp [stamp,k,m,forget]

def palette (P : Levels) : Diagram P where
  cells := stamps
  cut := fun {p _} _ x => forget p x
  stay q x := by
    cases x with
    | none => rfl
    | some pair =>
      obtain ⟨⟨i,h⟩,b⟩ := pair
      simp [forget,stamp,h]
  iter := by
    intro i j k h _ x
    cases x with
    | none => rfl
    | some pair => exact forgetting h _ _

def colour (p : Level P) : Ink → Section (palette P)
  | .blank => ⟨fun _ => none,fun _ => rfl⟩
  | .red => ⟨fun q => stamp q p false,fun h => forgetting h p false⟩
  | .blue => ⟨fun q => stamp q p true,fun h => forgetting h p true⟩

def dyes (p : Level P) : Triple (palette P) p where
  arms := colour p
  separate := by
    intro a b
    cases a <;> cases b <;> simp [colour,stamp,P.self,palette,stamps]
    all_goals intro h; cases h
  shared := by
    intro q h a b
    cases a <;> cases b <;> simp [colour,stamp,h] <;> rfl

theorem size (q : Level P) : ((palette P).cells q).values.length = minimum q := by
  change (none :: ((both (floorRows q) bit).values.map some)).length = _
  have bound {X : Type} (l : List X) :
      (l.flatMap fun x => [false,true].map (Prod.mk x)).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm];rfl
  rw [List.length_cons,List.length_map]
  unfold both
  dsimp only [bit]
  rw [bound]
  simp only [List.length_map,List.length_attach,minimum,Nat.add_comm]

theorem sharp (P : Levels) :
    Codense (palette P) ∧ ∀ (B : Diagram P), Codense B →
      ∀ q, ((palette P).cells q).values.length ≤ (B.cells q).values.length :=
  ⟨recover dyes,fun _ law q => (size q).symm ▸ lower_bound law q⟩

end Catena.Marks
