import SupportedTests

/-! Equivalence of scalar policy codes and a subobject classifier.
    A caller may change context before it checks the result. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

theorem scalar_truth (H : AllMatches C) (p : Power C.empty) : ∃ o : Truth C, o.obj = p.obj := by
  obtain ⟨yes,hy⟩ := p.quoteTest (universal (C.empty ⊠ C.empty))
  have holds {T : C.Obj} (x y : T ⟶ C.empty) : p.member.accepts (x ≫ yes ⋈ y) :=
    (hy x y).mpr trivial
  have mark {X : C.Obj} (v : X ⟶ p.obj) (b : X ⟶ C.empty) :
      v = C.forget X ≫ yes ↔ p.member.accepts (v ⋈ b) := by
    constructor
    · rintro rfl
      exact holds _ _
    · intro hv
      apply p.ext
      intro T t a
      have h := stable p.member _ t hv
      rw [pack_sub,C.trivial (t ≫ b),← C.trivial a] at h
      rw [← C.assoc]
      exact ⟨fun _ => holds _ _,fun _ => h⟩
  refine ⟨⟨p.obj,yes,?_,?_⟩,rfl⟩
  · intro X P
    obtain ⟨f,h⟩ := p.quoteTest (pull H (C.first X C.empty) P)
    refine ⟨f,fun {T} x => ?_⟩
    rw [mark _ (C.forget T),h]
    change P.accepts ((x ⋈ C.forget T) ≫ C.first X C.empty) ↔ _
    rw [C.take₁]
  · intro X f g h
    apply p.ext
    intro T x a
    rw [← mark,← mark,h]

def truthTest (H : AllMatches C) (o : Truth C) {X : C.Obj} (f : X ⟶ o.obj) : Test X :=
  pull H (f ⋈ C.forget X ≫ o.yes) (diagonal o.obj)

theorem truthTest_spec (H : AllMatches C) (o : Truth C) (f : X ⟶ o.obj) (x : T ⟶ X) :
    (truthTest H o f).accepts x ↔ x ≫ f = C.forget T ≫ o.yes := by
  change (diagonal o.obj).accepts (x ≫ (f ⋈ C.forget X ≫ o.yes)) ↔ _
  rw [pack_sub,diag_pair,← C.assoc,C.trivial (x ≫ C.forget X)]

theorem truth_scalar (H : AllMatches C) (o : Truth C) : Nonempty (Power C.empty) := by
  refine ⟨o.obj,truthTest H o (C.first o.obj C.empty),?_,?_⟩
  · intro X R
    obtain ⟨f,h⟩ := o.name (pull H (C.ident X ⋈ C.forget X) R)
    refine ⟨f,fun {T} x a => ?_⟩
    rw [truthTest_spec,C.take₁,h]
    change R.accepts (x ≫ (C.ident X ⋈ C.forget X)) ↔ _
    rw [pack_sub,C.right,C.trivial (x ≫ C.forget X),C.trivial a]
  · intro X f g h
    apply o.ext
    intro T x
    have w := h x (C.forget T)
    rwa [truthTest_spec,truthTest_spec,C.take₁,C.take₁] at w

/-- The actual truth pullback. Vertices and tests are arbitrary and
    the witness is unique on the nose. -/
def Classifies (o : Truth C) (m : A ⟶ X) (f : X ⟶ o.obj) :=
  m ≫ f = C.forget A ≫ o.yes ∧
  ∀ {T : C.Obj} (x : T ⟶ X), x ≫ f = C.forget T ≫ o.yes →
    ∃ a : T ⟶ A, a ≫ m = x ∧ ∀ b : T ⟶ A, b ≫ m = x → b = a

theorem classifier (o : Truth C) (m : A ⟶ X) (h : Monic m) :
    Monic o.yes ∧ ∃ f : X ⟶ o.obj, Classifies o m f ∧
      ∀ g : X ⟶ o.obj, Classifies o m g → g = f := by
  obtain ⟨f,hf⟩ := o.name (observed m h)
  refine ⟨fun x y _ => (C.trivial x).trans (C.trivial y).symm,f,⟨?_,?_⟩,?_⟩
  · exact (hf m).mpr ⟨C.ident A,C.left m⟩
  · intro T x hx
    obtain ⟨a,e⟩ := (hf x).mp hx
    exact ⟨a,e,fun b d => h b a (d.trans e.symm)⟩
  · intro g w
    apply o.ext
    intro T x
    rw [hf]
    constructor
    · intro hx
      obtain ⟨a,e,_⟩ := w.2 x hx
      exact ⟨a,e⟩
    · rintro ⟨a,rfl⟩
      rw [C.assoc,w.1,← C.assoc,C.trivial (a ≫ C.forget A)]

end Catena.Universal
