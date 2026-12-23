import EquivalentFrames

/-! Move a supported predicate across the comparison. Testing
    on the represented contexts suffices by stability and isomorphism. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Comparison

universe w z
variable {C : Frame.{u,v}} {D : Frame.{w,z}} {X Y Z A B E T : C.Obj}

variable (F : Interpretation C D)

def descend (p : Test (F.obj X)) : Test X where
  accepts x := p.accepts (F.map x)
  support := by
    obtain ⟨A,m,h,s⟩ := p.support
    obtain ⟨B,⟨i⟩⟩ := F.represents A
    obtain ⟨n,e⟩ := F.full (i.to ≫ m)
    refine ⟨B,n,(mapped_mono F).mp ?_,?_⟩
    · intro T a b eq
      rw [e,← D.assoc,← D.assoc] at eq
      exact cancel_right i (h _ _ eq)
    · intro T x
      rw [s,← factors F,e]
      constructor
      · rintro ⟨y,k⟩
        exact ⟨y ≫ i.back,by rw [D.assoc,← D.assoc i.back,i.returnTrip,D.left,k]⟩
      · rintro ⟨y,k⟩
        exact ⟨y ≫ i.to,by rw [D.assoc,k]⟩

def separate (X A : C.Obj) : F.obj (X ⊠ A) ⟶ F.obj X ⊠ F.obj A :=
  F.map (C.first X A) ⋈ F.map (C.second X A)

theorem joint (x : T ⟶ X) (a : T ⟶ A) :
    F.map (x ⋈ a) ≫ separate F X A = (F.map x ⋈ F.map a) := by
  rw [separate,pack_sub,← F.composition,← F.composition,C.take₁,C.take₂]

theorem faithful_pair (X A : C.Obj) : Monic (separate F X A) := by
  apply check_mono F
  intro T p q e
  obtain ⟨x,rfl⟩ := F.full p
  obtain ⟨y,rfl⟩ := F.full q
  have l := congrArg (fun z => z ≫ D.first (F.obj X) (F.obj A)) e
  have r := congrArg (fun z => z ≫ D.second (F.obj X) (F.obj A)) e
  unfold separate at l r
  rw [D.assoc,D.assoc,D.take₁,← F.composition,← F.composition] at l
  rw [D.assoc,D.assoc,D.take₂,← F.composition,← F.composition] at r
  exact congrArg F.map (pair_ext (F.faithful _ _ l) (F.faithful _ _ r))

theorem lift_pair (p : Test (X ⊠ A)) :
    ∃ q : Test (F.obj X ⊠ F.obj A), ∀ {T : C.Obj} (x : T ⟶ X) (a : T ⟶ A),
      q.accepts (F.map x ⋈ F.map a) ↔ p.accepts (x ⋈ a) := by
  obtain ⟨B,m,h,k⟩ := p.support
  have mono : Monic (F.map m ≫ separate F X A) := by
    intro T x y e
    rw [← D.assoc,← D.assoc] at e
    exact (mapped_mono F).mpr h x y (faithful_pair F X A _ _ e)
  refine ⟨observed _ mono,?_⟩
  intro T x a
  rw [k,← factors F,← joint F]
  constructor
  · rintro ⟨y,e⟩
    rw [← D.assoc] at e
    exact ⟨y,faithful_pair F X A _ _ e⟩
  · rintro ⟨y,e⟩
    exact ⟨y,by rw [← D.assoc,e]⟩

theorem after_iso {P Q R : D.Obj} (p : Test R) (x : P ⟶ R) (i : Iso Q P) :
    p.accepts x ↔ p.accepts (i.to ≫ x) := by
  refine ⟨fun h => stable p _ i.to h,fun h => ?_⟩
  have w := stable p _ i.back h
  rwa [← D.assoc,i.returnTrip,D.left] at w

theorem power_detects {A : D.Obj} (p : Power A) (c d : F.obj X ⟶ p.obj)
    (a : ∀ {T : C.Obj} (x : T ⟶ X) (u : F.obj T ⟶ A),
      p.member.accepts (F.map x ≫ c ⋈ u) ↔ p.member.accepts (F.map x ≫ d ⋈ u)) : c = d := by
  apply p.ext
  intro R x u
  obtain ⟨T,⟨i⟩⟩ := F.represents R
  obtain ⟨y,e⟩ := F.full (i.to ≫ x)
  rw [after_iso _ _ i,after_iso _ (x ≫ d ⋈ u) i,pack_sub,pack_sub,← D.assoc,← D.assoc,← e]
  exact a y _

end Catena.Universal.Comparison
