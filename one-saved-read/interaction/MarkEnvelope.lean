import MarkTables

/-! Fix any finite list of recodings. Keep every possible response
at each level that respects them. An output is charged once per
distinct function on compatible input marks. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {B X Y : Diagram P} {p q : Level P}

def onList {T : Type} (l : List T) (u : T → Prop) [DecidablePred u] :
    Decidable (∀ t ∈ l, u t) :=
  if e : l.all (fun t => decide (u t)) then
    .isTrue fun _ h => of_decide_eq_true (List.all_eq_true.mp e _ h)
  else
    .isFalse fun h => e (List.all_eq_true.mpr fun i m => decide_eq_true (h i m))

def Obeys (R : Tests B) (p : Level P) (v : Map X B → Row B p) :=
  ∀ r ∈ R, ∀ d : Map X B, v (through d r) = r.read p (v d)

instance obeysTest (R : Tests B) (p : Level P) (v : Map X B → Row B p) :
    Decidable (Obeys R p v) :=
  @onList _ R _ fun _ => @every _ (maps X B) _ fun _ => inferInstance

abbrev Answer (R : Tests B) (X : Diagram P) (p : Level P) :=
  {v : Map X B → Row B p // Obeys R p v}

def answers (R : Tests B) (X : Diagram P) (p : Level P) : Catalogue :=
  let s : Scan (Map X B → Row B p) := scanPi (drawings X B) (fun _ => scan (B.cells p))
  let usable := @select _ s (Obeys R p) (obeysTest R p)
  letI : DecidableEq (Map X B → Row B p) := decideSame (maps _ _)
  ⟨Answer R X p,usable.list,usable.contains,inferInstance⟩

variable {R : Tests B}

def down (h : P.sees p q) (v : Answer R X q) : Answer R X p :=
  ⟨fun d => B.cut h (v.val d),by
    intro r m d
    dsimp only
    rw [v.property r m,r.agree]⟩

def envelope (R : Tests B) (X : Diagram P) : Diagram P where
  cells := answers R X
  cut := fun h v => down h v
  stay p _ := Subtype.ext (funext fun _ => B.stay p _)
  iter h k _ := Subtype.ext (funext fun _ => B.iter h k _)

def sample (R : Tests B) (X : Diagram P) : Transfer B X (envelope R X) :=
  fun d => ⟨fun _ x => x.val d,fun _ _ => rfl⟩

theorem tested (R : Tests B) (X : Diagram P) : Pass R (sample R X) := by
  intro r m d
  exact same fun _ x => x.property r m d

variable {F : Transfer B X Y}

def factor (t : Pass R F) : Map Y (envelope R X) where
  read p y := ⟨fun d => (F d).read p y,by
    intro r m d
    dsimp only
    rw [t r m d]; rfl⟩
  agree := by
    intro i j h y
    exact Subtype.ext (funext fun d => (F d).agree h y)

theorem realize (t : Pass R F) (d : Map X B) :
    through (factor t) (sample R X d) = F d := rfl

theorem only (t : Pass R F) (g : Map Y (envelope R X))
    (h : ∀ d, through g (sample R X d) = F d) : g = factor t := by
  apply same
  intro i y
  apply Subtype.ext
  exact funext fun d => congrArg (fun z : Map Y B => z.read i y) (h d)

end Catena.Marks
