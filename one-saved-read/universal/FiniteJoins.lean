import Catalogues
import Relay

/-! Save and restore a pair only if the two observations agree.
    The shared interface and the saved context can both be empty. -/
namespace Catena.Universal.Finite

variable {A B D X : Catalogue}

def join (f : finite.Term A D) (g : finite.Term B D) :
    Glue (C:=finite) (A:=A) (B:=B) (D:=D) f g where
  meet := filter (both A B) fun z => decide (f z.1 = g z.2)
  l x := x.val.1
  r x := x.val.2
  agrees := funext fun x => of_decide_eq_true x.property
  cover a b agrees := ⟨fun x => ⟨(a x,b x),decide_eq_true (congrFun agrees x)⟩,rfl,rfl⟩
  unique _ _ l r := funext fun x => Subtype.ext (Prod.ext (congrFun l x) (congrFun r x))

def save (f : A.val → D.val) (g : B.val → D.val) (a : A.val) (b : B.val) :
    Option (join (A:=A) (B:=B) (D:=D) f g).meet.val :=
  if h : f a = g b then some ⟨(a,b),decide_eq_true h⟩ else none

theorem save_iff (f : A.val → D.val) (g : B.val → D.val) (a : A.val) (b : B.val)
    (z : (join (A:=A) (B:=B) (D:=D) f g).meet.val) :
    save (A:=A) (B:=B) (D:=D) f g a b = some z ↔
    (join (A:=A) (B:=B) (D:=D) f g).l z = a ∧
    (join (A:=A) (B:=B) (D:=D) f g).r z = b := by
  constructor
  · unfold save
    split
    · intro e
      cases Option.some.inj e
      exact ⟨rfl,rfl⟩
    · intro e; contradiction
  · rintro ⟨rfl,rfl⟩
    unfold save
    split
    · rfl
    · rename_i h
      exact False.elim (h (congrFun (join (A:=A) (B:=B) (D:=D) f g).agrees z))

theorem refuse_iff (f : A.val → D.val) (g : B.val → D.val) (a : A.val) (b : B.val) :
    save (A:=A) (B:=B) (D:=D) f g a b = none ↔ f a ≠ g b := by
  unfold save
  split
  · exact ⟨fun e => by contradiction,fun ne => False.elim (ne (by assumption))⟩
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩

theorem finite_joins : PortableJoins finite :=
  interoperability_iff.mpr fun {_ _ _} f g => ⟨join f g⟩

end Catena.Universal.Finite
