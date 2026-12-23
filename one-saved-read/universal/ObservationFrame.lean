import Init

/-! Observation contexts, pure substitutions and stable tests.
    Terms are at observational equality. An object need not have points.
    A product pairs contextual values. It does not duplicate a budget. -/
universe u v
namespace Catena.Universal

structure Frame where
  Obj : Type u
  Term : Obj → Obj → Type v
  ident (A : Obj) : Term A A
  comp {A B D : Obj} : Term A B → Term B D → Term A D
  left {A B : Obj} (f : Term A B) : comp (ident A) f = f
  right {A B : Obj} (f : Term A B) : comp f (ident B) = f
  assoc {A B D E : Obj} (f : Term A B) (g : Term B D) (h : Term D E) :
    comp (comp f g) h = comp f (comp g h)
  empty : Obj
  forget (A : Obj) : Term A empty
  trivial {A : Obj} (f : Term A empty) : f = forget A
  joint : Obj → Obj → Obj
  first (A B : Obj) : Term (joint A B) A
  second (A B : Obj) : Term (joint A B) B
  pack {X A B : Obj} : Term X A → Term X B → Term X (joint A B)
  take₁ {X A B : Obj} (x : Term X A) (y : Term X B) : comp (pack x y) (first A B) = x
  take₂ {X A B : Obj} (x : Term X A) (y : Term X B) : comp (pack x y) (second A B) = y
  rebuild {X A B : Obj} (h : Term X (joint A B)) :
    pack (comp h (first A B)) (comp h (second A B)) = h

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

scoped notation:20 X:21 " ⟶ " Y:20 => Frame.Term _ X Y
scoped notation:80 f:81 " ≫ " g:80 => Frame.comp _ f g
scoped notation:62 A:63 " ⊠ " B:62 => Frame.joint _ A B
scoped notation:75 x:76 " ⋈ " y:75 => Frame.pack _ x y

theorem pair_ext {p q : X ⟶ A ⊠ B}
    (l : p ≫ C.first A B = q ≫ C.first A B)
    (r : p ≫ C.second A B = q ≫ C.second A B) : p = q := by
  calc
    p = _ := (C.rebuild p).symm
    _ = q := by rw [l,r,C.rebuild]

theorem pack_sub (t : T ⟶ X) (f : X ⟶ A) (g : X ⟶ B) :
    t ≫ (f ⋈ g) = t ≫ f ⋈ t ≫ g := by
  apply pair_ext
  · rw [C.assoc, C.take₁, C.take₁]
  · rw [C.assoc, C.take₂, C.take₂]

theorem pack_split (f : A ⊠ B ⟶ Y) (g : A ⊠ B ⟶ Y)
    (h : ∀ {T : C.Obj} (a : T ⟶ A) (b : T ⟶ B), (a ⋈ b) ≫ f = (a ⋈ b) ≫ g) : f = g := by
  have w := h (C.first A B) (C.second A B)
  have e : (C.first A B ⋈ C.second A B) = C.ident (A ⊠ B) := by
    apply pair_ext
    · rw [C.take₁,C.left]
    · rw [C.take₂,C.left]
  rwa [e,C.left,C.left] at w

def Monic (m : A ⟶ B) : Prop :=
  ∀ {X : C.Obj} (x y : X ⟶ A), x ≫ m = y ≫ m → x = y

theorem ident_monic (X : C.Obj) : Monic (C.ident X) := by
  intro T x y k
  rwa [C.right,C.right] at k

/-- A compatible pair of histories has a unique joint history.
    Requiring the interface for all pairs includes empty matches. -/
structure Glue (f : A ⟶ D) (g : B ⟶ D) where
  meet : C.Obj
  l : meet ⟶ A
  r : meet ⟶ B
  agrees : l ≫ f = r ≫ g
  cover : ∀ {T : C.Obj} (a : T ⟶ A) (b : T ⟶ B), a ≫ f = b ≫ g →
    ∃ t : T ⟶ meet, t ≫ l = a ∧ t ≫ r = b
  unique : ∀ {T : C.Obj} (x y : T ⟶ meet), x ≫ l = y ≫ l → x ≫ r = y ≫ r → x = y

def AllMatches (C : Frame) : Prop :=
  ∀ {A B D : C.Obj} (f : A ⟶ D) (g : B ⟶ D), Nonempty (Glue f g)

/-- Tests are witnessed by subcontexts. Members are exactly the
    substitutions factoring through the inclusion. This is stronger
    than just a downward closed collection of substitutions. -/
structure Test (X : C.Obj) where
  accepts : ∀ {T : C.Obj}, (T ⟶ X) → Prop
  support : ∃ (A : C.Obj) (m : A ⟶ X), Monic m ∧
    ∀ {T : C.Obj} (x : T ⟶ X), accepts x ↔ ∃ a : T ⟶ A, a ≫ m = x

def observed (m : A ⟶ X) (h : Monic m) : Test X where
  accepts x := ∃ a, a ≫ m = x
  support := ⟨A,m,h,fun _ => Iff.rfl⟩

theorem stable (R : Test X) (x : T ⟶ X) (u : Y ⟶ T) (h : R.accepts x) :
    R.accepts (u ≫ x) := by
  obtain ⟨_,m,_,cover⟩ := R.support
  obtain ⟨a,rfl⟩ := (cover x).mp h
  exact (cover _).mpr ⟨u ≫ a,C.assoc _ _ _⟩

def pull (H : AllMatches C) (f : X ⟶ Y) (P : Test Y) : Test X where
  accepts x := P.accepts (x ≫ f)
  support := by
    obtain ⟨A,m,h,hs⟩ := P.support
    obtain ⟨s⟩ := H f m
    refine ⟨s.meet,s.l,?_,?_⟩
    · intro T x y k
      apply s.unique x y k
      apply h
      rw [C.assoc,C.assoc,← s.agrees,← C.assoc,k,C.assoc]
    · intro T x
      rw [hs]
      constructor
      · rintro ⟨w,e⟩
        obtain ⟨z,l,_⟩ := s.cover x w e.symm
        exact ⟨z,l⟩
      · rintro ⟨z,rfl⟩
        exact ⟨z ≫ s.r,by rw [C.assoc,← s.agrees, C.assoc]⟩

end Catena.Universal
