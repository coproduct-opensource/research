import ObservationFrame

/-! Observed truth and parameterized predicates. No truth-value
    object, exponentials or decision procedures are assumed in a Frame. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

def universal (X : C.Obj) : Test X where
  accepts _ := True
  support := ⟨X,C.ident X,ident_monic X,fun x => ⟨fun _ => ⟨x,C.right x⟩,fun _ => trivial⟩⟩

def diagonal (X : C.Obj) : Test (X ⊠ X) where
  accepts x := x ≫ C.first X X = x ≫ C.second X X
  support := by
    refine ⟨X,C.ident X ⋈ C.ident X,?_,?_⟩
    · intro T a b e
      have h := congrArg (fun x => x ≫ C.first X X) e
      simp only [Frame.assoc, Frame.take₁, Frame.right] at h
      exact h
    · intro T x
      constructor
      · intro h
        exact ⟨x ≫ C.first X X, by
          rw [pack_sub,C.right]
          apply pair_ext
          · rw [C.take₁]
          · rw [C.take₂,h]⟩
      · rintro ⟨a,rfl⟩
        rw [C.assoc,C.assoc,C.take₁,C.take₂]

theorem diag_pair (x y : T ⟶ X) : (diagonal X).accepts (x ⋈ y) ↔ x = y := by
  change ((x ⋈ y) ≫ C.first X X = (x ⋈ y) ≫ C.second X X) ↔ _
  rw [C.take₁,C.take₂]

theorem equalizer (H : AllMatches C) (f g : X ⟶ Y) :
    ∃ (E : C.Obj) (m : E ⟶ X), Monic m ∧
      ∀ {T : C.Obj} (x : T ⟶ X), x ≫ f = x ≫ g ↔ ∃ e : T ⟶ E, e ≫ m = x := by
  obtain ⟨E,m,k,d⟩ := (pull H (f ⋈ g) (diagonal Y)).support
  refine ⟨E,m,k,fun x => ?_⟩
  rw [← d]
  change _ ↔ (diagonal Y).accepts (_ ≫ (f ⋈ g))
  rw [pack_sub,diag_pair]

/-- A membership test for codes of predicates with input A. Completeness
    ranges over every supported test and every parameter context. -/
structure Power (A : C.Obj) where
  obj : C.Obj
  member : Test (obj ⊠ A)
  quoteTest : ∀ {X : C.Obj} (R : Test (X ⊠ A)), ∃ c : X ⟶ obj,
    ∀ {T : C.Obj} (x : T ⟶ X) (a : T ⟶ A),
      member.accepts (x ≫ c ⋈ a) ↔ R.accepts (x ⋈ a)
  ext : ∀ {X : C.Obj} (c d : X ⟶ obj),
    (∀ {T : C.Obj} (x : T ⟶ X) (a : T ⟶ A),
      member.accepts (x ≫ c ⋈ a) ↔ member.accepts (x ≫ d ⋈ a)) → c = d

def Powers (C : Frame) := ∀ A : C.Obj, Nonempty (Power A)

/-- Classification as a test at *every* substitution, including those
    with no global point. The associated square is proved below. -/
structure Truth (C : Frame) where
  obj : C.Obj
  yes : C.empty ⟶ obj
  name : ∀ {X : C.Obj} (P : Test X), ∃ f : X ⟶ obj,
    ∀ {T : C.Obj} (x : T ⟶ X), x ≫ f = C.forget T ≫ yes ↔ P.accepts x
  ext : ∀ {X : C.Obj} (f g : X ⟶ obj),
    (∀ {T : C.Obj} (x : T ⟶ X),
     x ≫ f = C.forget T ≫ yes ↔ x ≫ g = C.forget T ≫ yes) → f = g

def extend (k : X ⟶ Y) (A : C.Obj) : X ⊠ A ⟶ Y ⊠ A :=
  C.first X A ≫ k ⋈ C.second X A

theorem extend_pair (k : X ⟶ Y) (x : T ⟶ X) (a : T ⟶ A) :
    (x ⋈ a) ≫ extend k A = (x ≫ k ⋈ a) := by
  rw [extend,pack_sub,← C.assoc,C.take₁,C.take₂]

/-- Evaluation with the usual beta rule and uniqueness of transposes. -/
structure Space (A B : C.Obj) where
  obj : C.Obj
  eval : obj ⊠ A ⟶ B
  curry : ∀ {X : C.Obj} (f : X ⊠ A ⟶ B), ∃ k : X ⟶ obj,
    extend k A ≫ eval = f ∧ ∀ g : X ⟶ obj, extend g A ≫ eval = f → g = k

structure Elementary (C : Frame) : Prop where
  matchesAll : AllMatches C
  truth : Nonempty (Truth C)
  closed : ∀ A B : C.Obj, Nonempty (Space A B)

end Catena.Universal
