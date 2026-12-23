import PeerRequirements

/-! A client sees a reply in a joint trial. An explicit refusal can
    be a reply. Lack of a reply supplies no negative observation.
    Neither stability nor representability is built into this type. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Calls

open Laws
variable {C : Frame.{u,v}} {A B D E T U X Y Z : C.Obj}

structure Call (A B : C.Obj) where
  replies : ∀ {T : C.Obj}, (T ⟶ A) → (T ⟶ B) → Prop
  fixed : ∀ {T : C.Obj} {x : T ⟶ A} {a b : T ⟶ B}, replies x a → replies x b → a = b

theorem call_ext {p q : Call A B}
    (h : ∀ {T : C.Obj} (x : T ⟶ A) (y : T ⟶ B), p.replies x y ↔ q.replies x y) :
    p = q := by
  cases p
  cases q
  congr
  exact funext fun T => funext fun x => funext fun y => propext (h x y)

def send (f : A ⟶ B) : Call A B where
  replies x y := x ≫ f = y
  fixed a b := a.symm.trans b

/-- A lossless encoder has a partial decoder. Its domain consists
    exactly of messages in the image of the encoder at the trial. -/
def parse (f : A ⟶ B) (faithful : Monic f) : Call B A where
  replies x y := y ≫ f = x
  fixed a b := faithful _ _ (a.trans b.symm)

def chain (p : Call A B) (q : Call B D) : Call A D where
  replies x z := ∃ y, p.replies x y ∧ q.replies y z
  fixed := by
    rintro T x a b ⟨y,h,t⟩ ⟨z,k,v⟩
    obtain rfl := p.fixed h k
    exact q.fixed t v

theorem chain_assoc (p : Call A B) (q : Call B D) (r : Call D E) :
    chain (chain p q) r = chain p (chain q r) := by
  apply call_ext
  intro T x z
  constructor
  · rintro ⟨b,⟨a,t,u⟩,v⟩
    exact ⟨a,t,b,u,v⟩
  · rintro ⟨a,t,b,u,v⟩
    exact ⟨b,⟨a,t,u⟩,v⟩

theorem chain_right (p : Call A B) : chain p (send (C.ident B)) = p := by
  apply call_ext
  intro T x y
  constructor
  · rintro ⟨a,h,(e : a ≫ C.ident B = y)⟩
    rwa [← e,C.right]
  · exact fun h => ⟨y,h,C.right y⟩

theorem chain_left (p : Call A B) : chain (send (C.ident A)) p = p := by
  apply call_ext
  intro T x y
  constructor
  · rintro ⟨a,(e : x ≫ C.ident A = a),h⟩
    rwa [← e,C.right] at h
  · exact fun h => ⟨x,C.right x,h⟩

/-- An implementation can have any code, including multiple programs
    per call. These are its observable behaviors after erasing code. -/
structure Engine (C : Frame) where
  admits : ∀ {A B : C.Obj}, Call A B → Prop

def Forwards (M : Engine C) :=
  ∀ {A B : C.Obj} (f : A ⟶ B), M.admits (send f)

def Decodes (M : Engine C) :=
  ∀ {A B : C.Obj} (f : A ⟶ B) (h : Monic f), M.admits (parse f h)

def Sequences (M : Engine C) :=
  ∀ {A B D : C.Obj} (p : Call A B) (q : Call B D),
    M.admits p → M.admits q → M.admits (chain p q)

/-- Save positive observations. All continuations on the stated
    interface count. A receipt is a logical record, not a signature. -/
structure Record (p : Call A B) where
  saved : C.Obj
  input : saved ⟶ A
  output : saved ⟶ B
  store : ∀ {T : C.Obj}, (T ⟶ A) → (T ⟶ B) → (T ⟶ saved) → Prop

def records {p : Call A B} (r : Record p) : Save → Prop
  | .coverage => ∀ {T : C.Obj} (x : T ⟶ A) (y : T ⟶ B),
      p.replies x y → ∃ t, r.store x y t
  | .agreement => ∀ {T : C.Obj} (x : T ⟶ A) (y : T ⟶ B) (t : T ⟶ r.saved),
      r.store x y t → p.replies x y
  | .restoration => ∀ {T : C.Obj} (x : T ⟶ A) (y : T ⟶ B) (t : T ⟶ r.saved),
      r.store x y t → t ≫ r.input = x ∧ t ≫ r.output = y
  | .reachable => ∀ {T : C.Obj} (t : T ⟶ r.saved), ∃ x y, r.store x y t
  | .privacy => ∀ {T : C.Obj} (x : T ⟶ A) (y : T ⟶ B) (s t : T ⟶ r.saved),
      r.store x y s → r.store x y t →
      ∀ {Z : C.Obj} (observe : r.saved ⟶ Z), s ≫ observe = t ≫ observe

def Recorded (M : Engine C) :=
  ∀ {A B : C.Obj} (p : Call A B), M.admits p → ∃ r : Record p, ∀ k, records r k

end Catena.Universal.Calls
