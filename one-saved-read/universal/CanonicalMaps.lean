import FunctionCodes

/-! For the same observational frame, any two choices of universal
    objects are canonically interchangeable. The comparison maps
    preserve the given tests and are unique among maps doing so. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

structure Iso (A B : C.Obj) where
  to : A ⟶ B
  back : B ⟶ A
  retrace : to ≫ back = C.ident A
  returnTrip : back ≫ to = C.ident B

def Preserves (p q : Power A) (f : p.obj ⟶ q.obj) :=
  ∀ {T : C.Obj} (x : T ⟶ p.obj) (a : T ⟶ A),
    q.member.accepts (x ≫ f ⋈ a) ↔ p.member.accepts (x ⋈ a)

theorem power_inverse (p q : Power A) {f : p.obj ⟶ q.obj} {g : q.obj ⟶ p.obj}
    (hf : Preserves p q f) (hg : Preserves q p g) : f ≫ g = C.ident p.obj := by
  apply p.ext
  intro T x a
  rw [C.right,← C.assoc,hg,hf]

theorem power_iso (p q : Power A) :
    ∃ i : Iso p.obj q.obj, Preserves p q i.to ∧ Preserves q p i.back ∧
      ∀ f : p.obj ⟶ q.obj, Preserves p q f → f = i.to := by
  obtain ⟨f,hf⟩ := q.quoteTest p.member
  obtain ⟨g,hg⟩ := p.quoteTest q.member
  refine ⟨⟨f,g,power_inverse p q hf hg,power_inverse q p hg hf⟩,hf,hg,?_⟩
  exact fun h w => q.ext h f fun x a => (w x a).trans (hf x a).symm

theorem power_coherence (p q r : Power A) {f : p.obj ⟶ q.obj} {g : q.obj ⟶ r.obj}
    {k : p.obj ⟶ r.obj} (hf : Preserves p q f) (hg : Preserves q r g)
    (hk : Preserves p r k) : f ≫ g = k := by
  apply r.ext
  intro T x a
  rw [← C.assoc,hg,hf,hk]

theorem extend_id (A B : C.Obj) : extend (C.ident B) A = C.ident (B ⊠ A) := by
  apply pack_split
  intro T b a
  rw [extend_pair,C.right,C.right]

theorem space_inverse (s t : Space A B) {f : s.obj ⟶ t.obj} {g : t.obj ⟶ s.obj}
    (hf : extend f A ≫ t.eval = s.eval) (hg : extend g A ≫ s.eval = t.eval) :
    f ≫ g = C.ident s.obj := by
  apply space_ext s
  rw [extend_comp,C.assoc,hg,hf,extend_id,C.left]

theorem space_iso (s t : Space A B) :
    ∃ i : Iso s.obj t.obj, extend i.to A ≫ t.eval = s.eval ∧
      extend i.back A ≫ s.eval = t.eval ∧
      ∀ f : s.obj ⟶ t.obj, extend f A ≫ t.eval = s.eval → f = i.to := by
  obtain ⟨f,hf,k⟩ := t.curry s.eval
  obtain ⟨g,hg,_⟩ := s.curry t.eval
  exact ⟨⟨f,g,space_inverse s t hf hg,space_inverse t s hg hf⟩,hf,hg,k⟩

def Marks (p q : Truth C) (f : p.obj ⟶ q.obj) :=
  ∀ {T : C.Obj} (x : T ⟶ p.obj), x ≫ f = C.forget T ≫ q.yes ↔
    x = C.forget T ≫ p.yes

theorem truth_map (H : AllMatches C) (p q : Truth C) :
    ∃ f : p.obj ⟶ q.obj, Marks p q f := by
  obtain ⟨f,hf⟩ := q.name (truthTest H p (C.ident p.obj))
  exact ⟨f,fun x => by rw [hf,truthTest_spec,C.right]⟩

theorem truth_inverse (p q : Truth C) {f : p.obj ⟶ q.obj} {g : q.obj ⟶ p.obj}
    (hf : Marks p q f) (hg : Marks q p g) : f ≫ g = C.ident p.obj := by
  apply p.ext
  intro T x
  rw [C.right,← C.assoc,hg,hf]

theorem truth_iso (H : AllMatches C) (p q : Truth C) :
    ∃ i : Iso p.obj q.obj, Marks p q i.to ∧ Marks q p i.back ∧
      p.yes ≫ i.to = q.yes ∧ ∀ f, Marks p q f → f = i.to := by
  obtain ⟨f,hf⟩ := truth_map H p q
  obtain ⟨g,hg⟩ := truth_map H q p
  have unit : C.forget C.empty = C.ident C.empty := (C.trivial _).symm
  refine ⟨⟨f,g,truth_inverse p q hf hg,truth_inverse q p hg hf⟩,hf,hg,?_,?_⟩
  · have k := hf p.yes
    rw [unit,C.left,C.left] at k
    exact k.mpr rfl
  · exact fun h w => q.ext h f fun x => (w x).trans (hf x).symm

variable {f : A ⟶ D} {g : B ⟶ D}

theorem glue_inverse (s t : Glue f g) {i : s.meet ⟶ t.meet} {j : t.meet ⟶ s.meet}
    (hi : i ≫ t.l = s.l ∧ i ≫ t.r = s.r) (hj : j ≫ s.l = t.l ∧ j ≫ s.r = t.r) :
    i ≫ j = C.ident s.meet := by
  apply s.unique
  · rw [C.assoc,hj.1,hi.1,C.left]
  · rw [C.assoc,hj.2,hi.2,C.left]

theorem glue_iso (s t : Glue f g) :
    ∃ i : Iso s.meet t.meet, i.to ≫ t.l = s.l ∧ i.to ≫ t.r = s.r ∧
      ∀ k, k ≫ t.l = s.l → k ≫ t.r = s.r → k = i.to := by
  obtain ⟨i,hi⟩ := t.cover s.l s.r s.agrees
  obtain ⟨j,hj⟩ := s.cover t.l t.r t.agrees
  exact ⟨⟨i,j,glue_inverse s t hi hj,glue_inverse t s hj hi⟩,hi.1,hi.2,
    fun k e d => t.unique k i (e.trans hi.1.symm) (d.trans hi.2.symm)⟩

end Catena.Universal
