import ReplySpans

/-! The joint intermediate value is retained during sequencing.
    Chaining ordinary partial decoders already forces all pullbacks. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Calls

open Laws
variable {C : Frame.{u,v}} {A B D E T U X Y Z : C.Obj}

def compose (s : Part A B) (t : Part B D) (g : Glue s.output t.input) : Part A D where
  dom := g.meet
  input := g.l ≫ s.input
  output := g.r ≫ t.output
  mono := by
    intro X x y e
    rw [← C.assoc,← C.assoc] at e
    have same := s.mono _ _ e
    apply g.unique x y same
    apply t.mono
    rw [C.assoc,C.assoc,← g.agrees,← C.assoc,← C.assoc,same]

theorem execute_compose (s : Part A B) (t : Part B D) (g : Glue s.output t.input) :
    run (compose s t g) = chain (run s) (run t) := by
  apply call_ext
  intro X x z
  rw [trial]
  constructor
  · rintro ⟨u,rfl,rfl⟩
    change X ⟶ g.meet at u
    exact ⟨(u ≫ g.l) ≫ s.output,⟨u ≫ g.l,C.assoc _ _ _,rfl⟩,
      u ≫ g.r,by
        change (u ≫ g.r) ≫ t.input = (u ≫ g.l) ≫ s.output
        rw [C.assoc,C.assoc,g.agrees],C.assoc _ _ _⟩
  · rintro ⟨y,h,k⟩
    obtain ⟨l,a,b⟩ := (trial _ _ _).mp h
    obtain ⟨r,c,d⟩ := (trial _ _ _).mp k
    obtain ⟨u,e,w⟩ := g.cover l r (b.trans c.symm)
    refine ⟨u,?_,?_⟩
    · change u ≫ (g.l ≫ s.input) = x
      rw [← C.assoc,e,a]
    · change u ≫ (g.r ≫ t.output) = z
      rw [← C.assoc,w,d]

theorem closed (h : AllMatches C) {p : Call A B} {q : Call B D}
    (a : Presentable p) (b : Presentable q) : Presentable (chain p q) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  obtain ⟨g⟩ := h s.output t.input
  exact ⟨compose s t g,execute_compose s t g⟩

theorem base_of_exact {M : Engine C} (e : Exact M) (h : AllMatches C) : Base M :=
  ⟨fun f => (e _).mpr (canonical_forwards C f),
   fun f t => (e _).mpr (canonical_decodes C f t),
   fun p q a b => (e _).mpr (closed h ((e p).mp a) ((e q).mp b))⟩

def twin (D : C.Obj) := C.ident D ⋈ C.ident D

theorem lossless_twin (D : C.Obj) : Monic (twin D) := by
  intro T x y h
  unfold twin at h
  rw [pack_sub,pack_sub,C.right,C.right] at h
  have e := congrArg (fun z => z ≫ C.first D D) h
  rwa [C.take₁,C.take₁] at e

def compare (f : A ⟶ D) (g : B ⟶ D) : Call (A ⊠ B) D :=
  chain (send (C.first A B ≫ f ⋈ C.second A B ≫ g))
    (parse (twin D) (lossless_twin D))

theorem compare_iff (f : A ⟶ D) (g : B ⟶ D) (x : T ⟶ A ⊠ B) (y : T ⟶ D) :
    (compare f g).replies x y ↔
      (x ≫ C.first A B) ≫ f = y ∧ (x ≫ C.second A B) ≫ g = y := by
  change (∃ z, x ≫ (C.first A B ≫ f ⋈ C.second A B ≫ g) = z ∧ y ≫ twin D = z) ↔ _
  unfold twin
  rw [pack_sub,← C.assoc,← C.assoc]
  constructor
  · rintro ⟨_,rfl,e⟩
    rw [pack_sub,C.right] at e
    have l := congrArg (fun z => z ≫ C.first D D) e.symm
    have r := congrArg (fun z => z ≫ C.second D D) e.symm
    rw [C.take₁,C.take₁] at l
    rw [C.take₂,C.take₂] at r
    exact ⟨l,r⟩
  · rintro ⟨l,r⟩
    exact ⟨_,rfl,by rw [pack_sub,C.right,l,r]⟩

theorem gluing {f : A ⟶ D} {g : B ⟶ D} (h : Presentable (compare f g)) :
    Nonempty (Glue f g) := by
  obtain ⟨s,e⟩ := h
  have v : (run s).replies s.input s.output := ⟨C.ident _,C.left _,C.left _⟩
  rw [e,compare_iff] at v
  refine ⟨s.dom,s.input ≫ C.first A B,s.input ≫ C.second A B,v.1.trans v.2.symm,?_,?_⟩
  · intro T a b eq
    have k : (run s).replies (a ⋈ b) (a ≫ f) := by
      rw [e,compare_iff,C.take₁,C.take₂,eq]
      exact ⟨rfl,rfl⟩
    obtain ⟨t,l,_⟩ := (trial _ _ _).mp k
    exact ⟨t,by rw [← C.assoc,l,C.take₁],by rw [← C.assoc,l,C.take₂]⟩
  · intro T x y l r
    rw [← C.assoc,← C.assoc] at l r
    exact s.mono x y (pair_ext l r)

theorem must_glue {M : Engine C} (h : Base M) (saved : Recorded M) : AllMatches C :=
  fun f g => gluing (f:=f) (g:=g) ((representation h saved _).mp
    (h.2.2 _ _ (h.1 _) (h.2.1 (twin _) (lossless_twin _))))

theorem sequences_iff (C : Frame) :
    Sequences (operational C) ↔ AllMatches C :=
  ⟨fun w => must_glue ⟨canonical_forwards C,canonical_decodes C,w⟩ (canonical_records C),
   fun g {_ _ _} _ _ a b => closed g a b⟩

end Catena.Universal.Calls
