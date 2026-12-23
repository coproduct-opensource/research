import MarkScan
import MarkSource

/-! The triple criterion can be decided on the palette alone.
For the sufficiency proof the actual sections can also be supplied. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B : Diagram P}

def given {Q : Prop} [Decidable Q] (k : Q → Prop) [∀ h, Decidable (k h)] :
    Decidable (∀ h, k h) :=
  if h : Q then
    if yes : k h then .isTrue (fun _ => yes) else .isFalse (fun a => yes (a h))
  else .isTrue (fun e => False.elim (h e))

def coherent (f : ∀ i, Row B i) :=
  ∀ i j, ∀ e : P.sees i j, B.cut e (f j) = f i

instance decideCoherent (f : ∀ i, Row B i) : Decidable (coherent (B:=B) f) :=
  @every _ (scan P.points) _ fun _ =>
    @every _ (scan P.points) _ fun _ => given _

def sections (B : Diagram P) : Scan (Section B) :=
  let s := scanPi P.points (fun i => scan (B.cells i))
  image (select s (coherent (B:=B)))
    (fun f => ⟨f.val, fun {i j} => f.property i j⟩)
    (fun f => ⟨⟨f.val,fun _ _ => f.restrict⟩,rfl⟩)

def fork (p : Level P) (s : Ink → Section B) :=
  (∀ i j, (s i).val p = (s j).val p → i = j) ∧
  ∀ q, ¬ P.sees p q → ∀ i j, (s i).val q = (s j).val q

def colours : Scan Ink := scan ternary

instance decideFork (p : Level P) (s : Ink → Section B) : Decidable (fork p s) := by
  unfold fork
  letI : Decidable (∀ i j, (s i).val p = (s j).val p → i = j) :=
    @every _ colours _ fun _ => @every _ colours _ fun _ => inferInstance
  letI : Decidable (∀ q, ¬ P.sees p q → ∀ i j, (s i).val q = (s j).val q) :=
    @every _ (scan P.points) _ fun _ =>
      @given _ _ _ fun _ => @every _ colours _ fun _ => @every _ colours _ fun _ => inferInstance
  exact inferInstance

def triples (B : Diagram P) (p : Level P) : Scan (Triple B p) :=
  let s := scanPi ternary (fun _ => sections B)
  image (@select (Ink → Section B) s (fork p) (decideFork p))
    (fun t => ⟨t.val,fun {_ _} => t.property.1 _ _,t.property.2⟩)
    (fun t => ⟨⟨t.arms,fun _ _ h => t.separate h,t.shared⟩,rfl⟩)

instance hasTriple (B : Diagram P) (p : Level P) : Decidable (Nonempty (Triple B p)) :=
  match h : (triples B p).list with
  | [] => .isFalse (fun ⟨x⟩ => List.not_mem_nil (h ▸ (triples B p).contains x))
  | x::_ => .isTrue ⟨x⟩

instance decideRich (B : Diagram P) : Decidable (Rich B) :=
  every (scan P.points) (fun p => Nonempty (Triple B p))

def furnish (h : Rich B) : Basis B := fun p => choose (triples B p) (h p)

end Catena.Marks
