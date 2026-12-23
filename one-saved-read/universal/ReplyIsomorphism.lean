import CanonicalMaps
import ReplyComposition

/-! Morphisms of partial spans are unique when they exist. The
    order induced by preserving positive replies is exactly the order
    of factorization, and equivalence gives a unique isomorphism. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Calls

open Laws
variable {C : Frame.{u,v}} {A B D E T U X Y Z : C.Obj}

def Refines (p q : Call A B) :=
  ∀ {T : C.Obj} (x : T ⟶ A) (y : T ⟶ B), p.replies x y → q.replies x y

def Over (s t : Part A B) (f : s.dom ⟶ t.dom) :=
  f ≫ t.input = s.input ∧ f ≫ t.output = s.output

theorem represents {s t : Part A B} :
    Refines (run s) (run t) ↔ ∃ f, Over s t f := by
  constructor
  · intro h
    exact h s.input s.output ⟨C.ident _,C.left _,C.left _⟩
  · rintro ⟨f,l,r⟩ U x y ok
    obtain ⟨u,rfl,rfl⟩ := (trial _ _ _).mp ok
    apply (trial _ _ _).mpr
    exact ⟨u ≫ f,by rw [C.assoc,l],by rw [C.assoc,r]⟩

theorem unique {s t : Part A B} {f g : s.dom ⟶ t.dom}
    (a : Over s t f) (b : Over s t g) : f = g :=
  t.mono f g (a.1.trans b.1.symm)

theorem over_comp {s t u : Part A B} {f : s.dom ⟶ t.dom} {g : t.dom ⟶ u.dom}
    (a : Over s t f) (b : Over t u g) : Over s u (f ≫ g) :=
  ⟨by rw [C.assoc,b.1,a.1],by rw [C.assoc,b.2,a.2]⟩

theorem inverse {s t : Part A B} {f : s.dom ⟶ t.dom} {g : t.dom ⟶ s.dom}
    (a : Over s t f) (b : Over t s g) : f ≫ g = C.ident s.dom :=
  unique (over_comp a b) ⟨C.left _,C.left _⟩

def Isomorphic (s t : Part A B) := ∃ i : Iso s.dom t.dom, Over s t i.to

theorem isomorphic_iff {s t : Part A B} : Isomorphic s t ↔ run s = run t := by
  constructor
  · rintro ⟨i,a⟩
    have b : Over t s i.back := by
      constructor
      · rw [← a.1,← C.assoc,i.returnTrip,C.left]
      · rw [← a.2,← C.assoc,i.returnTrip,C.left]
    exact call_ext fun x y => ⟨(represents.mpr ⟨_,a⟩) x y,(represents.mpr ⟨_,b⟩) x y⟩
  · intro e
    obtain ⟨f,a⟩ := (represents (s:=s) (t:=t)).mp (fun _ _ h => e ▸ h)
    obtain ⟨g,b⟩ := (represents (s:=t) (t:=s)).mp (fun _ _ h => e.symm ▸ h)
    exact ⟨⟨f,g,inverse a b,inverse b a⟩,a⟩

theorem maps_unique {s t : Part A B} {i j : Iso s.dom t.dom}
    (a : Over s t i.to) (b : Over s t j.to) : i = j := by
  have to := unique a b
  have back : i.back = j.back := by
    calc
      i.back = i.back ≫ C.ident _ := (C.right _).symm
      _ = j.back := by rw [← j.retrace,← to,← C.assoc,i.returnTrip,C.left]
  cases i
  cases j
  congr

theorem chain_refines {p q : Call A B} {r t : Call B D} (hp : Refines p q) (hr : Refines r t) :
    Refines (chain p r) (chain q t) := by
  rintro X x y ⟨z,h,k⟩
  exact ⟨z,hp x z h,hr z y k⟩

theorem interchangeable {p p' : Part A B} {q q' : Part B D}
    (i : Isomorphic p p') (j : Isomorphic q q') (g : Glue p.output q.input)
    (g' : Glue p'.output q'.input) :
    Isomorphic (compose p q g) (compose p' q' g') := by
  rw [isomorphic_iff,execute_compose,execute_compose,isomorphic_iff.mp i,isomorphic_iff.mp j]

theorem associates (p : Part A B) (q : Part B D) (r : Part D E)
    (g : Glue p.output q.input) (h : Glue q.output r.input)
    (k : Glue (compose p q g).output r.input) (l : Glue p.output (compose q r h).input) :
    Isomorphic (compose (compose p q g) r k) (compose p (compose q r h) l) := by
  rw [isomorphic_iff,execute_compose,execute_compose,execute_compose,execute_compose,chain_assoc]

end Catena.Universal.Calls
