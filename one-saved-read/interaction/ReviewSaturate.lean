import ReviewMarker

/-! Allow arbitrary names of the same stored record. A literal
    occurrence of the public bit and closure of the supplied
    formats under renaming are not required. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {K : Kit} {A B D E X Y : Site}

def together (p : Move A B) (q : Move D E) : Move (Views.pair A D) (Views.pair B E) :=
  model.pack (model.comp (model.first A D) p) (model.comp (model.second A D) q)

theorem together_comp (p : Move A B) (q : Move D E) (r : Move B X) (s : Move E Y) :
    model.comp (together p q) (together r s) =
    together (model.comp p r) (model.comp q s) := rfl

def jointIso (i : Iso (C:=model) A B) (j : Iso (C:=model) D E) :
    Iso (C:=model) (Views.pair A D) (Views.pair B E) where
  to := together i.to j.to
  back := together i.back j.back
  retrace := by erw [together_comp,i.retrace,j.retrace]; rfl
  returnTrip := by erw [together_comp,i.returnTrip,j.returnTrip]; rfl

theorem names (k : K.has A) : Stores K A := ⟨A,k,⟨Comparison.identity (C:=model) _⟩⟩

def renamed (K : Kit) : Kit where
  has := Stores K
  blank := names K.blank
  join := by
    rintro A B ⟨X,x,⟨i⟩⟩ ⟨Y,y,⟨j⟩⟩
    exact ⟨_,K.join x y,⟨jointIso i j⟩⟩

def inclusion (K : Kit) : Comparison.Interpretation (frame K) (frame (renamed K)) where
  obj a := ⟨a.val,names a.property⟩
  map f := f
  identity _ := rfl
  composition _ _ := rfl
  faithful _ _ e := e
  full k := ⟨k,rfl⟩
  represents := by
    intro a
    obtain ⟨X,x,⟨i⟩⟩ := a.property
    exact ⟨⟨X,x⟩,⟨i.to,i.back,i.retrace,i.returnTrip⟩⟩

theorem dename (c : Formats.Complete (renamed K)) : Formats.Complete K := by
  intro X
  obtain ⟨_,⟨Y,y,⟨j⟩⟩,⟨i⟩⟩ := c X
  exact ⟨Y,y,⟨Comparison.linkIso (D:=model) j i⟩⟩

/-- A split idempotent in the ambient semantics already has a
    representative among the stored formats when equalizers exist. -/
theorem split_range (h : AllMatches (frame K)) (a : K.has A)
    (i : Move X A) (r : Move A X) (e : model.comp i r = model.ident X) :
    Stores K X := by
  let U : Local K := ⟨A,a⟩
  let p := model.comp r i
  have rr : model.comp p r = r := by erw [show p = model.comp _ _ from rfl,
    model.assoc,e,model.right]
  have ii : model.comp i p = i := by erw [show p = model.comp _ _ from rfl,
    ← model.assoc,e,model.left]
  have pp : model.comp p p = p :=
    (model.assoc r i p).trans (congrArg (model.comp r) ii)
  obtain ⟨D,m,inj,records⟩ := equalizer (C:=frame K) (X:=U) (Y:=U) h p (model.ident A)
  change Local K at D
  change Move D.val A at m
  have fixed : model.comp m p = m := (records (T:=D) m).mpr ⟨model.ident _,rfl⟩
  obtain ⟨g,f⟩ := (records (T:=U) p).mp pp
  change Move A D.val at g
  change model.comp g m = p at f
  refine ⟨_,D.property,⟨model.comp m r,model.comp i g,?_,?_⟩⟩
  · apply inj (X:=D)
    change model.comp (model.comp (model.comp m r) (model.comp i g)) m = m
    erw [model.assoc,model.assoc,model.assoc,f,ii]
    exact fixed
  · erw [model.assoc,← model.assoc g,f,rr,e]

end Catena.Audit.Geometry
