import TableMarks

/-! Each policy respects the blank and independent pairs. Keeping a
    public-only distinction in a product still leaves it without
    an owner, even if the other component has many private rows. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions.Models

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {k : Key}


variable {X Y Z : Marked}

theorem reached {a b : X.base.guest.val} (h : X.quiet a b)
    (i : X.base.owner.val) (p : X.base.report i = a ∨ X.base.report i = b) : a = b := by
  by_cases e : a = b
  · exact e
  obtain ⟨r,s⟩ := X.empty _ _ h e
  exact (p.elim (r i) (s i)).elim

def combine (X Y : Marked) : Marked where
  base := Views.pair X.base Y.base
  live := X.live ∧ Y.live
  connection u v := X.connection u.1 v.1 ∧ Y.connection u.2 v.2
  shared _ := ⟨X.shared _,Y.shared _⟩
  quiet u v := X.quiet u.1 v.1 ∧ Y.quiet u.2 v.2
  equal _ := ⟨X.equal _,Y.equal _⟩
  empty _ _ h ne :=
    ⟨fun i e => ne (Prod.ext (reached h.1 i.1 (.inl (congrArg Prod.fst e)))
                            (reached h.2 i.2 (.inl (congrArg Prod.snd e)))),
     fun i e => ne (Prod.ext (reached h.1 i.1 (.inr (congrArg Prod.fst e)))
                            (reached h.2 i.2 (.inr (congrArg Prod.snd e))))⟩
  tied x y := X.tied x.1 y.1 ∧ Y.tied x.2 y.2
  refl _ := ⟨X.refl _,Y.refl _⟩
  safe _ _ h := Prod.ext (X.safe _ _ h.1) (Y.safe _ _ h.2)

structure Arrow (k : Key) (X Y : Marked) where
  val : Move X.base Y.base
  law : Respects k X Y val

theorem unique {f g : Arrow k X Y} (h : f.val = g.val) : f = g := by
  cases f;cases g;congr

def connect (f : Arrow k X Y) (g : Arrow k Y Z) : Arrow k X Z where
  val := model.comp f.val g.val
  law := by
    have a := f.law
    have b := g.law
    cases k
    · exact fun e => b (a e)
    all_goals exact fun _ _ h => b _ _ (a _ _ h)

def tandem (f : Arrow k Z X) (g : Arrow k Z Y) : Arrow k Z (combine X Y) where
  val := model.pack f.val g.val
  law := by
    have a := f.law
    have b := g.law
    cases k
    · exact fun e => ⟨a e,b e⟩
    all_goals exact fun _ _ h => ⟨a _ _ h,b _ _ h⟩

def frameFor (k : Key) : Frame where
  Obj := Marked
  Term := Arrow k
  ident _ := ⟨model.ident _,by
    cases k
    · exact id
    all_goals exact fun _ _ h => h⟩
  comp := connect
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  empty := marked unit
  forget _ := ⟨model.forget _,by
    cases k
    · exact fun _ => trivial
    · exact fun _ _ _ => trivial
    · exact fun _ _ _ => .inl rfl
    · exact fun _ _ _ => rfl⟩
  trivial _ := unique (Views.ext (fun _ => rfl) (fun _ => rfl))
  joint := combine
  first _ _ := ⟨model.first _ _,by
    cases k
    · exact And.left
    all_goals exact fun _ _ h => h.1⟩
  second _ _ := ⟨model.second _ _,by
    cases k
    · exact And.right
    all_goals exact fun _ _ h => h.2⟩
  pack := tandem
  take₁ _ _ := rfl
  take₂ _ _ := rfl
  rebuild _ := rfl

end Catena.Instructions.Models
