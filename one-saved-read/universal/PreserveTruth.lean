import PreserveRecords

/-! Power objects survive a change of representation in either
    direction. No section of the object or program map is assumed. -/
universe u v w z
namespace Catena.Universal.Comparison

variable {C : Frame.{u,v}} {D : Frame.{w,z}} {X Y Z A B T : C.Obj}
  {L P Q R : D.Obj} (F : Interpretation C D)

theorem preimage (i : Iso (F.obj A) P) (f : F.obj T ⟶ P) :
    ∃ a : T ⟶ A, F.map a ≫ i.to = f := by
  obtain ⟨a,e⟩ := F.full (f ≫ i.back)
  exact ⟨a,by rw [e,D.assoc,i.returnTrip,D.right]⟩

theorem match_tests (i : Iso (F.obj X) Q) (j : Iso (F.obj A) P)
    (p q : Test (Q ⊠ P))
    (e : ∀ {T : C.Obj} (x : T ⟶ X) (a : T ⟶ A),
      p.accepts (F.map x ≫ i.to ⋈ F.map a ≫ j.to) ↔
      q.accepts (F.map x ≫ i.to ⋈ F.map a ≫ j.to))
    (y : R ⟶ Q) (b : R ⟶ P) : p.accepts (y ⋈ b) ↔ q.accepts (y ⋈ b) := by
  obtain ⟨T,⟨k⟩⟩ := F.represents R
  obtain ⟨x,hx⟩ := preimage F i (k.to ≫ y)
  obtain ⟨a,ha⟩ := preimage F j (k.to ≫ b)
  rw [after_iso p _ k,after_iso q _ k,pack_sub,← hx,← ha]
  exact e x a

def along (u : Q ⟶ L) (v : P ⟶ R) : Q ⊠ P ⟶ L ⊠ R :=
  D.first Q P ≫ u ⋈ D.second Q P ≫ v

theorem along_pair {M : D.Obj} (x : M ⟶ Q) (y : M ⟶ P)
    (u : Q ⟶ L) (v : P ⟶ R) :
    (x ⋈ y) ≫ along u v = (x ≫ u ⋈ y ≫ v) := by
  rw [along,pack_sub,← D.assoc,← D.assoc,D.take₁,D.take₂]

theorem forward_power (h : AllMatches D) (p : Power A) (i : Iso (F.obj A) P) :
    ∃ t : Power P, t.obj = F.obj p.obj := by
  obtain ⟨q,hq⟩ := lift_pair F p.member
  let test := pull h (along (D.ident (F.obj p.obj)) i.back) q
  have reads {U : C.Obj} (x : U ⟶ p.obj) (a : U ⟶ A) :
      test.accepts (F.map x ⋈ F.map a ≫ i.to) ↔ p.member.accepts (x ⋈ a) := by
    change q.accepts (_ ≫ along _ _) ↔ _
    rw [along_pair,D.right,D.assoc,i.retrace,D.right,hq]
  refine ⟨⟨F.obj p.obj,test,?_,?_⟩,rfl⟩
  · intro Y r
    obtain ⟨X,⟨j⟩⟩ := F.represents Y
    let s := descend F (pull h (separate F X A ≫ along j.to i.to) r)
    obtain ⟨d,w⟩ := p.quoteTest s
    let c := j.back ≫ F.map d
    refine ⟨c,?_⟩
    intro T x a
    have e {U : C.Obj} (u : U ⟶ X) (v : U ⟶ A) :
        (pull h (extend c P) test).accepts (F.map u ≫ j.to ⋈ F.map v ≫ i.to) ↔
        r.accepts (F.map u ≫ j.to ⋈ F.map v ≫ i.to) := by
      change test.accepts (_ ≫ extend c P) ↔ _
      unfold c
      rw [extend_pair,D.assoc,← D.assoc j.to,j.retrace,
        D.left,← F.composition,reads,w]
      change r.accepts (F.map (u ⋈ v) ≫ (separate F X A ≫ along j.to i.to)) ↔ _
      rw [← D.assoc,joint,along_pair]
    have k := match_tests F j i (pull h (extend c P) test) r e x a
    change test.accepts ((x ⋈ a) ≫ extend c P) ↔ _ at k
    rwa [extend_pair] at k
  · intro Y c d e
    obtain ⟨X,⟨j⟩⟩ := F.represents Y
    obtain ⟨u,hu⟩ := F.full (j.to ≫ c)
    obtain ⟨v,hv⟩ := F.full (j.to ≫ d)
    apply cancel_left j
    rw [← hu,← hv]
    apply congrArg F.map
    apply p.ext
    intro T x a
    rw [← reads,← reads,F.composition,F.composition,hu,hv,← D.assoc,← D.assoc]
    exact e _ _

include F in
theorem invariant : Elementary C ↔ Elementary D := by
  refine ⟨fun h => ?_,elementary F⟩
  have k : AllMatches D := forward_matches F h.matchesAll
  apply necessity k
  intro B
  obtain ⟨A,⟨i⟩⟩ := F.represents B
  obtain ⟨p⟩ := sufficiency h A
  obtain ⟨q,_⟩ := forward_power F k p i
  exact ⟨q⟩

end Catena.Universal.Comparison
