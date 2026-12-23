import CanonicalMaps

/-! Transport across a fully faithful and essentially surjective
    interpretation. Each object is represented locally. There is no
    axiom choosing a global inverse functor. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Comparison

universe w z
variable {C : Frame.{u,v}} {D : Frame.{w,z}} {X Y Z A B E T : C.Obj}

structure Interpretation (C D : Frame) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, (X ⟶ Y) → (obj X ⟶ obj Y)
  identity : ∀ X, map (C.ident X) = D.ident (obj X)
  composition : ∀ {X Y Z : C.Obj} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map f ≫ map g
  faithful : ∀ {X Y : C.Obj} (f g : X ⟶ Y), map f = map g → f = g
  full : ∀ {X Y : C.Obj} (k : obj X ⟶ obj Y), ∃ f, map f = k
  represents : ∀ A : D.Obj, ∃ X, Nonempty (Iso (obj X) A)

def identity (A : C.Obj) : Iso A A := ⟨C.ident _,C.ident _,C.left _,C.left _⟩

theorem cancel_left (i : Iso A B) {f g : B ⟶ X} (h : i.to ≫ f = i.to ≫ g) : f = g := by
  have e := congrArg (fun t => i.back ≫ t) h
  rwa [← C.assoc,← C.assoc,i.returnTrip,C.left,C.left] at e

theorem cancel_right (i : Iso A B) {f g : X ⟶ A} (h : f ≫ i.to = g ≫ i.to) : f = g := by
  have e := congrArg (fun t => t ≫ i.back) h
  rwa [C.assoc,C.assoc,i.retrace,C.right,C.right] at e

variable (F : Interpretation C D)

theorem check_mono {P Q : D.Obj} (f : P ⟶ Q)
    (h : ∀ {X : C.Obj} (a b : F.obj X ⟶ P), a ≫ f = b ≫ f → a = b) : Monic f := by
  intro T x y eq
  obtain ⟨X,⟨i⟩⟩ := F.represents T
  exact cancel_left i (h _ _ (by rw [D.assoc,D.assoc,eq]))

theorem mapped_mono {m : A ⟶ B} : Monic (F.map m) ↔ Monic m := by
  constructor
  · intro h T x y e
    apply F.faithful
    apply h
    rw [← F.composition,← F.composition,e]
  · intro h
    apply check_mono F
    intro T a b e
    obtain ⟨x,rfl⟩ := F.full a
    obtain ⟨y,rfl⟩ := F.full b
    rw [← F.composition,← F.composition] at e
    exact congrArg F.map (h x y (F.faithful _ _ e))

theorem factors (m : A ⟶ X) (x : T ⟶ X) :
    (∃ b, b ≫ F.map m = F.map x) ↔ ∃ a, a ≫ m = x := by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨a,rfl⟩ := F.full b
    exact ⟨a,F.faithful _ _ ((F.composition _ _).trans e)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨F.map a,(F.composition _ _).symm⟩

include F in
theorem gluing (H : AllMatches D) : AllMatches C := by
  intro A B Z f g
  obtain ⟨s⟩ := H (F.map f) (F.map g)
  obtain ⟨U,⟨i⟩⟩ := F.represents s.meet
  obtain ⟨l,hl⟩ := F.full (i.to ≫ s.l)
  obtain ⟨r,hr⟩ := F.full (i.to ≫ s.r)
  refine ⟨U,l,r,F.faithful _ _ ?_,?_,?_⟩
  · rw [F.composition,F.composition,hl,hr,D.assoc,D.assoc,s.agrees]
  · intro T a b agree
    obtain ⟨t,k,w⟩ := s.cover (F.map a) (F.map b)
      (by rw [← F.composition,← F.composition,agree])
    obtain ⟨x,hx⟩ := F.full (t ≫ i.back)
    refine ⟨x,F.faithful _ _ ?_,F.faithful _ _ ?_⟩
    · rw [F.composition,hx,hl,D.assoc,← D.assoc i.back,i.returnTrip,D.left,k]
    · rw [F.composition,hx,hr,D.assoc,← D.assoc i.back,i.returnTrip,D.left,w]
  · intro T x y a b
    apply F.faithful
    apply cancel_right i
    apply s.unique
    · rw [D.assoc,D.assoc,← hl,← F.composition,← F.composition,a]
    · rw [D.assoc,D.assoc,← hr,← F.composition,← F.composition,b]

end Catena.Universal.Comparison
