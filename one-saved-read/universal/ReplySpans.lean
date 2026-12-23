import CallObservations

/-! Represent a partial deterministic reply by a span with a monic
    input leg. Its existence follows from five observable storage laws.
    Construct the reverse direction by parsing then sending. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Calls

open Laws
variable {C : Frame.{u,v}} {A B D E T U X Y Z : C.Obj}

structure Part (A B : C.Obj) where
  dom : C.Obj
  input : dom ⟶ A
  output : dom ⟶ B
  mono : Monic input

def run (s : Part A B) := chain (parse s.input s.mono) (send s.output)

theorem trial (s : Part A B) (x : T ⟶ A) (y : T ⟶ B) :
    (run s).replies x y ↔ ∃ t, t ≫ s.input = x ∧ t ≫ s.output = y := Iff.rfl

theorem restrict (s : Part A B) {x : T ⟶ A} {y : T ⟶ B}
    (h : (run s).replies x y) (e : U ⟶ T) : (run s).replies (e ≫ x) (e ≫ y) := by
  obtain ⟨t,rfl,rfl⟩ := (trial _ _ _).mp h
  exact ⟨e ≫ t,C.assoc _ _ _,C.assoc _ _ _⟩

def receipt (s : Part A B) : Record (run s) where
  saved := s.dom
  input := s.input
  output := s.output
  store x y t := t ≫ s.input = x ∧ t ≫ s.output = y

theorem faithful (s : Part A B) (k : Save) : records (receipt s) k := by
  cases k with
  | coverage => exact fun _ _ h => h
  | agreement => exact fun _ _ t h => ⟨t,h⟩
  | restoration => exact fun _ _ _ h => h
  | reachable => exact fun _ => ⟨_,_,rfl,rfl⟩
  | privacy =>
    intro T x y t u a b Z o
    exact congrArg (fun w => w ≫ o) (s.mono t u (a.1.trans b.1.symm))

variable {p : Call A B} {r : Record p}

theorem reads (h : ∀ k, records r k) (t : T ⟶ r.saved) :
    r.store (t ≫ r.input) (t ≫ r.output) t := by
  obtain ⟨x,y,k⟩ := h .reachable t
  obtain ⟨a,b⟩ := h .restoration _ _ _ k
  rwa [a,b]

theorem positive (h : ∀ k, records r k) (t : T ⟶ r.saved) :
    p.replies (t ≫ r.input) (t ≫ r.output) :=
  h .agreement _ _ _ (reads h t)

theorem lossless (h : ∀ k, records r k) : Monic r.input := by
  intro T t u eq
  have e := positive h t
  rw [eq] at e
  have same := reads h t
  rw [eq,p.fixed e (positive h u)] at same
  have answer := h .privacy _ _ t u same (reads h u) (C.ident r.saved)
  rwa [C.right,C.right] at answer

def extract (h : ∀ k, records r k) : Part A B :=
  ⟨r.saved,r.input,r.output,lossless h⟩

theorem readback (h : ∀ k, records r k) : run (extract h) = p := by
  apply call_ext
  intro T x y
  rw [trial]
  constructor
  · rintro ⟨t,rfl,rfl⟩
    exact positive h t
  · intro ok
    obtain ⟨t,e⟩ := h .coverage _ _ ok
    exact ⟨t,h .restoration _ _ _ e⟩

def Presentable (p : Call A B) := ∃ s : Part A B, run s = p

theorem recording_iff (p : Call A B) :
    (∃ r : Record p, ∀ k, records r k) ↔ Presentable p := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨extract h,readback h⟩
  · rintro ⟨s,rfl⟩
    exact ⟨receipt s,faithful s⟩

variable {M : Engine C}

theorem replies_stable (h : Recorded M) (ok : M.admits p)
    {x : T ⟶ A} {y : T ⟶ B} (e : p.replies x y) (f : U ⟶ T) :
    p.replies (f ≫ x) (f ≫ y) := by
  obtain ⟨s,rfl⟩ := (recording_iff _).mp (h p ok)
  exact restrict _ e _

def operational (C : Frame) : Engine C := ⟨Presentable⟩

theorem canonical_records (C : Frame) : Recorded (operational C) :=
  fun p ok => (recording_iff p).mpr ok

theorem canonical_forwards (C : Frame) : Forwards (operational C) := by
  intro A B f
  refine ⟨⟨A,C.ident A,f,ident_monic _⟩,?_⟩
  apply call_ext
  intro T x y
  rw [trial]
  constructor
  · rintro ⟨t,(e : t ≫ C.ident A = x),h⟩
    rw [C.right] at e
    subst x
    exact h
  · exact fun h => ⟨x,C.right x,h⟩

theorem canonical_decodes (C : Frame) : Decodes (operational C) := by
  intro A B f m
  exact ⟨⟨A,f,C.ident A,m⟩,chain_right (parse f m)⟩

def Base (M : Engine C) := Forwards M ∧ Decodes M ∧ Sequences M
def Exact (M : Engine C) := ∀ {A B : C.Obj} (p : Call A B), M.admits p ↔ Presentable p

theorem implements (h : Base M) (s : Part A B) : M.admits (run s) :=
  h.2.2 _ _ (h.2.1 _ s.mono) (h.1 _)

theorem representation (h : Base M) (audit : Recorded M) : Exact M := by
  intro A B p
  refine ⟨fun ok => (recording_iff p).mp (audit p ok),?_⟩
  rintro ⟨s,rfl⟩
  exact implements h s

end Catena.Universal.Calls
