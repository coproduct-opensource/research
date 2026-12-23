import MarkSafety

/-! Explicit finite catalogues of compatible tables. These are for
the existence proof and small examples. Enumerating every function
can be exponentially more expensive than checking a proposed one. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {X Y : Diagram P}
variable {T U : Type}

def decideSame (s : Scan T) [DecidableEq U] : DecidableEq (T → U) :=
  fun f g =>
    letI := every s (fun t => f t = g t)
    if h : ∀ t, f t = g t then isTrue (funext h)
    else isFalse fun e => h (congrFun e)

abbrev Matrix (X Y : Diagram P) := ∀ p, Row X p → Row Y p

def Compatible (m : Matrix X Y) :=
  ∀ i j, ∀ t : P.sees i j, ∀ x, Y.cut t (m j x) = m i (X.cut t x)

instance compatibleTest (m : Matrix X Y) : Decidable (Compatible (X:=X) (Y:=Y) m) :=
  @every _ (scan P.points) _ fun _ =>
    @every _ (scan P.points) _ fun j =>
      @given _ _ _ fun _ => @every _ (scan (X.cells j)) _ fun _ => inferInstance

def maps (X Y : Diagram P) : Scan (Map X Y) :=
  let s := scanPi P.points (fun j =>
    scanPi (X.cells j) (fun _ => scan (Y.cells j)))
  let u := @select _ s (Compatible (X:=X) (Y:=Y)) (compatibleTest (X:=X) (Y:=Y))
  image u (fun t => ⟨t.val,fun {i j} => t.property i j⟩)
    fun f => ⟨⟨f.read,fun _ _ => f.agree⟩,rfl⟩

def mapsEq (X Y : Diagram P) : DecidableEq (Map X Y) :=
  fun f g =>
    letI := @every _ (scan P.points) (fun p => ∀ x, f.read p x = g.read p x)
      fun p => every (scan (X.cells p)) _
    if h : ∀ p x, f.read p x = g.read p x then isTrue (same h)
    else isFalse (fun e => h fun _ _ => e ▸ rfl)

def drawings (X Y : Diagram P) : Catalogue :=
  ⟨Map X Y,(maps X Y).list,(maps X Y).contains,mapsEq X Y⟩

abbrev Tests (B : Diagram P) := List (Map B B)

def Pass (R : Tests B) (F : Transfer B X Y) := ∀ r ∈ R, Commutes F r

def allTests (B : Diagram P) : Tests B := (maps B B).list

theorem all_iff (F : Transfer B X Y) : Pass (allTests B) F ↔ Uniform F :=
  ⟨fun h r => h r ((maps _ _).contains r),fun h r _ => h r⟩

end Catena.Marks
