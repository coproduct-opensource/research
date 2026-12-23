import MarkPaint

/-! Reconstruct one input coordinate for each output. The hypotheses
are tests on the transfer alone. No candidate source map is an input. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {B X Y : Diagram P} {p : Level P}

def view (a : Triple B p) (F : Transfer B X Y) (y : Row Y p)
    (w : Row X p → Ink) := decode a ((F (paint a w)).read p y)

theorem read_back (a : Triple B p) (F : Transfer B X Y) (y : Row Y p)
    (d : Map X B) (r : Row B p → Ink) (h : Commutes F (paint a r)) :
    view a F y (fun x => r (d.read p x)) = r ((F d).read p y) := by
  unfold view
  rw [← pulled,h,pulled,here,read_ink]

variable {F : Transfer B X Y} {a : Basis B}

theorem spot (a : Triple B p) (i j : Ink) :
    tint (shade a i) (shade a j) = flash i j := by
  have eq : shade a j = shade a i ↔ j = i := ⟨fun h => a.separate h,congrArg _⟩
  simp [flash,tint,eq]

def ChecksAt (t : Triple B p) (F : Transfer B X Y) :=
  ∀ b, Commutes F (paint t (tint b))

variable {t : Triple B p}

theorem white (h : ChecksAt t F) (y : Row Y p) :
    view (t) F y (fun _ => blank) = blank := by
  let d := paint (X:=X) (t) (fun _ => blank)
  have r := read_back (t) F y d _ (h (shade (t) red))
  have b := read_back (t) F y d _ (h (shade (t) blue))
  unfold d at r b
  simp only [here, spot] at r b
  let z := (F d).read p y
  by_cases e : z = shade (t) red
  · have ne : z ≠ shade (t) blue :=
      fun k => absurd ((t).separate (e.symm.trans k)) (by decide)
    exact b.trans (ite_eq_right ne)
  · exact r.trans (ite_eq_right e)

theorem from_input (h : ChecksAt t F) (y : Row Y p) (d : Map X B) :
    ∃ x, d.read p x = (F d).read p y := by
  let z := (F d).read p y
  cases e : (X.cells p).values.any (fun x => decide (d.read p x = z)) with
  | true =>
    obtain ⟨x,_,k⟩ := List.any_eq_true.mp e
    exact ⟨x,of_decide_eq_true k⟩
  | false =>
    have w := read_back (t) F y d _ (h z)
    have empty : (fun x => tint z (d.read p x)) = fun _ => blank := by
      funext x
      exact ite_eq_right (fun k => Bool.noConfusion
        (e.symm.trans (List.any_eq_true.mpr ⟨x,(X.cells p).member _,decide_eq_true k⟩)))
    rw [empty,white h] at w
    exact False.elim (by simp [z,tint] at w)

theorem binary (h : ChecksAt t F) (y : Row Y p) : Respects (view (t) F y) := by
  intro i w
  have r := read_back (t) F y (paint (t) w) _ (h (shade (t) i))
  obtain ⟨x,k⟩ := from_input h y (paint (t) w)
  unfold view
  rw [← k]
  rw [← k] at r
  simp only [here,spot,read_ink] at r ⊢
  exact r

def localOrigin (h : ChecksAt t F) (y : Row Y p) : Row X p :=
  (point (A:=X.cells p) _ (binary h y)).val

theorem localRead (h : ChecksAt t F) (y : Row Y p) (d : Map X B) :
    (F d).read p y = d.read p (localOrigin h y) := by
  let b := (F d).read p y
  have z := read_back (t) F y d _ (h b)
  rw [(point (A:=X.cells p) _ (binary h y)).property] at z
  change tint b (d.read p (localOrigin h y)) = tint b b at z
  simp [tint] at z
  exact z.symm

def origin (h : Checks a F) (p : Level P) (y : Row Y p) : Row X p :=
  localOrigin (t:=a p) (F:=F) (h p) y

theorem reproduce (h : Checks a F) (p : Level P) (y : Row Y p) (d : Map X B) :
    (F d).read p y = d.read p (origin h p y) :=
  localRead (t:=a p) (F:=F) (h p) y d

theorem distinguish (a : Triple B p) {u v : Row X p}
    (h : ∀ d : Map X B, d.read p u = d.read p v) : u = v := by
  have q := h (paint a (dot u))
  rw [here,here] at q
  have e : dot u u = dot u v := a.separate q
  simp [dot] at e
  exact e.symm

def extract (h : Checks a F) : Map Y X where
  read := origin h
  agree := by
    intro i j t y
    apply distinguish (a i)
    intro d
    rw [← d.agree,← reproduce h,← reproduce h,(F d).agree]

theorem computed (h : Checks a F) : F = wires (extract h) := by
  exact funext fun d => same fun p y => reproduce h p y d

theorem faithful (a : Basis B) {f g : Map Y X}
    (eq : wires (B:=B) f = wires g) : f = g := by
  apply same
  intro p y
  exact distinguish (a p) fun d => congrArg (fun G : Transfer B X Y => (G d).read p y) eq

theorem enough (a : Basis B) (F : Transfer B X Y) : Checks a F ↔ Uniform F := by
  constructor
  · intro h
    rw [computed h]
    exact stable _
  · exact fun h _ _ => h _

theorem recover (a : Basis B) : Codense B := by
  intro X Y F t
  have h := (enough a F).mpr t
  exact ⟨extract h,computed h,fun _ e => faithful a ((computed h).symm.trans e)⟩

end Catena.Marks
