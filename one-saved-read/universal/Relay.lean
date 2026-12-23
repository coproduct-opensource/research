import PolicyDelegation

/-! A peer saves a compatible pair of interactions and restores
    both independently. The stored interface ranges over admitted
    sessions. Storage may have extra unobservable implementation state. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

structure Relay (f : A ⟶ D) (g : B ⟶ D) where
  saved : C.Obj
  resumeLeft : saved ⟶ A
  resumeRight : saved ⟶ B
  stores : ∀ {X : C.Obj}, (X ⟶ A) → (X ⟶ B) → (X ⟶ saved) → Prop

structure Interoperates {f : A ⟶ D} {g : B ⟶ D} (r : Relay f g) : Prop where
  join : ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B), a ≫ f = b ≫ g → ∃ t, r.stores a b t
  valid : ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B) (t : X ⟶ r.saved),
    r.stores a b t → a ≫ f = b ≫ g
  faithful : ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B) (t : X ⟶ r.saved),
    r.stores a b t → t ≫ r.resumeLeft = a ∧ t ≫ r.resumeRight = b
  reachable : ∀ {X : C.Obj} (t : X ⟶ r.saved), ∃ a b, r.stores a b t
  privateResume : ∀ {X : C.Obj} (a : X ⟶ A) (b : X ⟶ B) (s t : X ⟶ r.saved),
    r.stores a b s → r.stores a b t → ∀ {Z : C.Obj} (observe : r.saved ⟶ Z),
      s ≫ observe = t ≫ observe

def PortableJoins (C : Frame) : Prop :=
  ∀ {A B D : C.Obj} (f : A ⟶ D) (g : B ⟶ D), ∃ r : Relay f g, Interoperates r

variable {f : A ⟶ D} {g : B ⟶ D} {r : Relay f g}

theorem restores (h : Interoperates r) (x : X ⟶ r.saved) :
    r.stores (x ≫ r.resumeLeft) (x ≫ r.resumeRight) x := by
  obtain ⟨a,b,s⟩ := h.reachable x
  obtain ⟨l,w⟩ := h.faithful a b x s
  rw [l,w]
  exact s

theorem restrict_session (h : Interoperates r)
    {a : X ⟶ A} {b : X ⟶ B} {t : X ⟶ r.saved}
    (k : r.stores a b t) (u : Y ⟶ X) :
    r.stores (u ≫ a) (u ≫ b) (u ≫ t) := by
  obtain ⟨l,w⟩ := h.faithful a b t k
  rw [← l,← w,← C.assoc,← C.assoc]
  exact restores h _

def asGlue (h : Interoperates r) : Glue f g where
  meet := r.saved
  l := r.resumeLeft
  r := r.resumeRight
  agrees := by
    have e := h.valid _ _ _ (restores h (C.ident r.saved))
    rwa [C.left,C.left] at e
  cover a b eq := by
    obtain ⟨t,s⟩ := h.join a b eq
    exact ⟨t,h.faithful a b t s⟩
  unique x y e d := by
    have same := restores h x
    rw [e,d] at same
    have k := h.privateResume _ _ x y same (restores h y) (C.ident r.saved)
    rwa [C.right,C.right] at k

abbrev asRelay (t : Glue f g) : Relay f g where
  saved := t.meet
  resumeLeft := t.l
  resumeRight := t.r
  stores a b x := x ≫ t.l = a ∧ x ≫ t.r = b

theorem resume (t : Glue f g) : Interoperates (asRelay t) := by
  refine ⟨fun a b eq => t.cover a b eq,?_,fun _ _ _ k => k,fun x => ⟨_,_,rfl,rfl⟩,?_⟩
  · rintro X _ _ x ⟨rfl,rfl⟩
    rw [C.assoc,t.agrees,C.assoc]
  · intro X a b x y h k Z obs
    have w := t.unique x y (h.1.trans k.1.symm) (h.2.trans k.2.symm)
    rw [w]

theorem interoperability_iff : PortableJoins C ↔ AllMatches C := by
  constructor
  · intro h A B D f g
    obtain ⟨_,w⟩ := h f g
    exact ⟨asGlue w⟩
  · intro h A B D f g
    obtain ⟨t⟩ := h f g
    exact ⟨asRelay t,resume t⟩

theorem no_relay (absent : ¬ Nonempty (Glue f g)) (r : Relay f g) : ¬ Interoperates r :=
  fun h => absent ⟨asGlue h⟩

theorem fundamental : PortableJoins C ∧ Offline C ↔ Elementary C := by
  rw [interoperability_iff]
  exact ⟨fun w => (threshold w.1).mp w.2,fun t => ⟨t.matchesAll,(threshold t.matchesAll).mpr t⟩⟩

end Catena.Universal
