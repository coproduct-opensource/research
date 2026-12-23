import TransportPowers

/-! Send a session to any implementation of its observations.
    Represent only the contexts used in the current proof. -/
universe u v w z
namespace Catena.Universal.Comparison

variable {C : Frame.{u,v}} {D : Frame.{w,z}} {X Y Z A B T : C.Obj}
  {L P Q R : D.Obj} (F : Interpretation C D)

theorem cancel_back (i : Iso P Q) {f g : R ⟶ Q} (h : f ≫ i.back = g ≫ i.back) :
    f = g := by
  have e := congrArg (fun u => u ≫ i.to) h
  rwa [D.assoc,D.assoc,i.returnTrip,D.right,D.right] at e

theorem forward_match {f : X ⟶ Z} {g : Y ⟶ Z} (s : Glue f g)
    (a : Iso (F.obj X) P) (b : Iso (F.obj Y) Q) (d : Iso (F.obj Z) R)
    (l : P ⟶ R) (r : Q ⟶ R)
    (lc : F.map f = a.to ≫ l ≫ d.back) (rc : F.map g = b.to ≫ r ≫ d.back) :
    ∃ t : Glue l r, t.meet = F.obj s.meet := by
  refine ⟨⟨F.obj s.meet,F.map s.l ≫ a.to,F.map s.r ≫ b.to,?_,?_,?_⟩,rfl⟩
  · apply cancel_back d
    rw [D.assoc,D.assoc,D.assoc,D.assoc,← lc,← rc,
      ← F.composition,← F.composition,s.agrees]
  · intro W x y eq
    obtain ⟨U,⟨i⟩⟩ := F.represents W
    obtain ⟨p,hp⟩ := F.full (i.to ≫ x ≫ a.back)
    obtain ⟨q,hq⟩ := F.full (i.to ≫ y ≫ b.back)
    have w : p ≫ f = q ≫ g := by
      apply F.faithful
      rw [F.composition,F.composition,hp,hq,lc,rc,D.assoc,D.assoc,D.assoc,D.assoc,
        ← D.assoc a.back,← D.assoc b.back,a.returnTrip,b.returnTrip,D.left,D.left,
        ← D.assoc x,← D.assoc y,eq]
    obtain ⟨k,h,j⟩ := s.cover p q w
    refine ⟨i.back ≫ F.map k,?_,?_⟩
    · rw [D.assoc,← D.assoc (F.map k),← F.composition,h,hp,← D.assoc i.back,
        ← D.assoc i.back,i.returnTrip,D.left,D.assoc,a.returnTrip,D.right]
    · rw [D.assoc,← D.assoc (F.map k),← F.composition,j,hq,← D.assoc i.back,
        ← D.assoc i.back,i.returnTrip,D.left,D.assoc,b.returnTrip,D.right]
  · intro W u v e h
    obtain ⟨U,⟨i⟩⟩ := F.represents W
    obtain ⟨p,hp⟩ := F.full (i.to ≫ u)
    obtain ⟨q,hq⟩ := F.full (i.to ≫ v)
    apply cancel_left i
    rw [← hp,← hq]
    apply congrArg F.map
    apply s.unique
    · apply F.faithful
      apply cancel_right a
      rw [F.composition,F.composition,hp,hq,D.assoc,D.assoc,D.assoc,D.assoc,e]
    · apply F.faithful
      apply cancel_right b
      rw [F.composition,F.composition,hp,hq,D.assoc,D.assoc,D.assoc,D.assoc,h]

include F in
theorem forward_matches (h : AllMatches C) : AllMatches D := by
  intro P Q R l r
  obtain ⟨A,⟨a⟩⟩ := F.represents P
  obtain ⟨B,⟨b⟩⟩ := F.represents Q
  obtain ⟨Z,⟨d⟩⟩ := F.represents R
  obtain ⟨f,hf⟩ := F.full (a.to ≫ l ≫ d.back)
  obtain ⟨g,hg⟩ := F.full (b.to ≫ r ≫ d.back)
  obtain ⟨s⟩ := h f g
  obtain ⟨t,_⟩ := forward_match F s a b d l r hf hg
  exact ⟨t⟩

end Catena.Universal.Comparison
