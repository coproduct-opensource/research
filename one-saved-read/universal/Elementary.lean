import FunctionCodes

/-! The two-way implication for arbitrary object and arrow universes.
    Each construction is local to its witnesses. No global choice of
    representatives of subobjects or function spaces is needed. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

theorem lift_test (o : Truth C) {Y : C.Obj} (m : B ⟶ Y) (h : Monic m) :
    ∃ l r : Y ⟶ o.obj, ∀ {T : C.Obj} (x : T ⟶ Y),
      x ≫ l = x ≫ r ↔ ∃ b : T ⟶ B, b ≫ m = x := by
  obtain ⟨l,hl⟩ := o.name (observed m h)
  refine ⟨l,C.forget Y ≫ o.yes,fun x => ?_⟩
  rw [← C.assoc,C.trivial (x ≫ C.forget Y)]
  exact hl x

/-- Cut a space of predicate-valued functions down to those whose
    values factor through the selected subobject at every argument. -/
theorem subspace (H : AllMatches C) (o : Truth C) (m : B ⟶ Y) (hm : Monic m)
    (s : Space A Y) (t : Space A o.obj) : Nonempty (Space A B) := by
  obtain ⟨l,r,hl⟩ := lift_test o m hm
  obtain ⟨p,hp,_⟩ := t.curry (s.eval ≫ l)
  obtain ⟨q,hq,_⟩ := t.curry (s.eval ≫ r)
  obtain ⟨E,i,hi,ei⟩ := equalizer H p q
  have cut {X : C.Obj} (x : X ⟶ s.obj) :
      (∃ g : X ⟶ E, g ≫ i = x) ↔ ∃ b : X ⊠ A ⟶ B, b ≫ m = extend x A ≫ s.eval := by
    rw [← ei,← hl]
    have lift (u : s.obj ⟶ t.obj) (v : Y ⟶ o.obj)
        (hu : extend u A ≫ t.eval = s.eval ≫ v) :
        extend (x ≫ u) A ≫ t.eval = (extend x A ≫ s.eval) ≫ v := by
      rw [extend_comp,C.assoc,hu,C.assoc]
    rw [← lift p l hp,← lift q r hq]
    exact ⟨fun e => by rw [e],space_ext t _ _⟩
  obtain ⟨ev,hev⟩ := (cut i).mp ⟨C.ident E,C.left i⟩
  have rule {X : C.Obj} (g : X ⟶ E) :
      (extend g A ≫ ev) ≫ m = extend (g ≫ i) A ≫ s.eval := by
    rw [C.assoc,hev,extend_comp,C.assoc]
  refine ⟨E,ev,?_⟩
  intro X f
  obtain ⟨x,hx,uniq⟩ := s.curry (f ≫ m)
  obtain ⟨g,hg⟩ := (cut x).mpr ⟨f,hx.symm⟩
  refine ⟨g,hm _ _ ?_,?_⟩
  · rw [rule,hg,hx]
  · intro k hk
    apply hi
    rw [hg]
    apply uniq
    rw [← rule,hk]

theorem necessity (H : AllMatches C) (P : Powers C) : Elementary C := by
  obtain ⟨unit⟩ := P C.empty
  obtain ⟨o,he⟩ := scalar_truth H unit
  refine ⟨H,⟨o⟩,?_⟩
  intro A B
  obtain ⟨p⟩ := P B
  obtain ⟨q⟩ := P (A ⊠ B)
  obtain ⟨s⟩ := power_space H p q
  obtain ⟨m,hm⟩ := singleton_embedding p
  obtain ⟨v⟩ := P (A ⊠ C.empty)
  obtain ⟨t⟩ := power_space H unit v
  apply subspace H o m hm s
  rw [he]
  exact t

theorem sufficiency (h : Elementary C) : Powers C := by
  intro A
  obtain ⟨o⟩ := h.truth
  obtain ⟨s⟩ := h.closed A o.obj
  refine ⟨s.obj,truthTest h.matchesAll o s.eval,?_,?_⟩
  · intro X R
    obtain ⟨f,hf⟩ := o.name R
    obtain ⟨k,hk,_⟩ := s.curry f
    refine ⟨k,fun {T} x a => ?_⟩
    rw [truthTest_spec,← extend_pair, C.assoc,hk,hf]
  · intro X c d eq
    apply space_ext s
    apply o.ext
    intro T z
    have e := eq (z ≫ C.first X A) (z ≫ C.second X A)
    rw [truthTest_spec, truthTest_spec, ← extend_pair c,← extend_pair d,
      C.rebuild,C.assoc,C.assoc] at e
    exact e

theorem powers_iff (H : AllMatches C) : Powers C ↔ Elementary C :=
  ⟨necessity H,sufficiency⟩

end Catena.Universal
