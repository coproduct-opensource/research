import ScalarApproval

/-! First construct function spaces *into* a predicate object by
    regrouping the two arguments. No exponential enters the premise. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

def associate (X A B : C.Obj) : (X ⊠ A) ⊠ B ⟶ X ⊠ (A ⊠ B) :=
  let u := C.first (X ⊠ A) B
  (u ≫ C.first X A) ⋈ (u ≫ C.second X A) ⋈ C.second (X ⊠ A) B

def separate (X A B : C.Obj) : X ⊠ A ⊠ B ⟶ (X ⊠ A) ⊠ B :=
  let t := C.second X (A ⊠ B)
  (C.first X (A ⊠ B) ⋈ t ≫ C.first A B) ⋈ t ≫ C.second A B

theorem associate_pack (x : T ⟶ X) (a : T ⟶ A) (b : T ⟶ B) :
    ((x ⋈ a) ⋈ b) ≫ associate X A B = x ⋈ a ⋈ b := by
  simp only [associate,pack_sub,← Frame.assoc, Frame.take₁,Frame.take₂]

theorem separate_pack (x : T ⟶ X) (a : T ⟶ A) (b : T ⟶ B) :
    (x ⋈ a ⋈ b) ≫ separate X A B = (x ⋈ a) ⋈ b := by
  simp only [separate,pack_sub,← Frame.assoc, Frame.take₁,Frame.take₂]

theorem power_space (H : AllMatches C) (p : Power B) (q : Power (A ⊠ B)) :
    Nonempty (Space A p.obj) := by
  obtain ⟨ev,hev⟩ := p.quoteTest (pull H (associate q.obj A B) q.member)
  have step {T : C.Obj} (x : T ⟶ q.obj) (a : T ⟶ A) (b : T ⟶ B) :
      p.member.accepts ((x ⋈ a) ≫ ev ⋈ b) ↔ q.member.accepts (x ⋈ a ⋈ b) := by
    rw [hev]
    change q.member.accepts (((x ⋈ a) ⋈ b) ≫ associate _ _ _) ↔ _
    rw [associate_pack]
  refine ⟨q.obj,ev,?_⟩
  intro X f
  obtain ⟨k,hk⟩ := q.quoteTest (pull H (separate X A B ≫ extend f B) p.member)
  have name {T : C.Obj} (x : T ⟶ X) (a : T ⟶ A) (b : T ⟶ B) :
      q.member.accepts (x ≫ k ⋈ a ⋈ b) ↔ p.member.accepts ((x ⋈ a) ≫ f ⋈ b) := by
    rw [hk]
    change p.member.accepts ((x ⋈ a ⋈ b) ≫ separate _ _ _ ≫ extend f B) ↔ _
    rw [← C.assoc,separate_pack,extend_pair]
  refine ⟨k,?_,?_⟩
  · apply p.ext
    intro T z b
    have h := step ((z ≫ C.first X A) ≫ k) (z ≫ C.second X A) b
    have w := name (z ≫ C.first X A) (z ≫ C.second X A) b
    rw [C.rebuild] at w
    rw [← C.assoc,extend,pack_sub,← C.assoc]
    exact h.trans w
  · intro g eq
    apply q.ext
    intro T x z
    let a := z ≫ C.first A B
    let b := z ≫ C.second A B
    have hz : (a ⋈ b) = z := C.rebuild _
    have w := name x a b
    rw [← eq,← C.assoc,extend_pair,step,hz] at w
    exact w.symm

/-- A is recovered as the subobject of singleton predicates on A. -/
theorem singleton_embedding (p : Power A) : ∃ s : A ⟶ p.obj, Monic s := by
  obtain ⟨s,hs⟩ := p.quoteTest (diagonal A)
  refine ⟨s,?_⟩
  intro X f g e
  have k := hs f g
  rw [e,hs,diag_pair,diag_pair] at k
  exact k.mp rfl

theorem space_ext (s : Space A B) (x y : X ⟶ s.obj)
    (e : extend x A ≫ s.eval = extend y A ≫ s.eval) : x = y := by
  obtain ⟨_,_,unique⟩ := s.curry (extend y A ≫ s.eval)
  exact (unique x e).trans (unique y rfl).symm

theorem extend_comp (g : X ⟶ Y) (k : Y ⟶ Z) (A : C.Obj) :
    extend (g ≫ k) A = extend g A ≫ extend k A := by
  apply pack_split
  intro T x a
  rw [← C.assoc,extend_pair,extend_pair,extend_pair,C.assoc]

end Catena.Universal
