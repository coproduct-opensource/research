import PreserveTruth

/-! Compose exact observations without choosing representatives
    for a whole class of programs at once. -/
universe u v w z
namespace Catena.Universal.Comparison

variable {C : Frame.{u,v}} {D : Frame.{w,z}} {X Y Z A B T : C.Obj}
  {L P Q R : D.Obj} (F : Interpretation C D)

universe i j
variable {E : Frame.{i,j}} (G : Interpretation D E)

def mapIso (x : Iso A B) : Iso (F.obj A) (F.obj B) where
  to := F.map x.to
  back := F.map x.back
  retrace := by rw [← F.composition,x.retrace,F.identity]
  returnTrip := by rw [← F.composition,x.returnTrip,F.identity]

def linkIso (x : Iso P Q) (y : Iso Q R) : Iso P R where
  to := x.to ≫ y.to
  back := y.back ≫ x.back
  retrace := by rw [D.assoc,← D.assoc y.to,y.retrace,D.left,x.retrace]
  returnTrip := by rw [D.assoc,← D.assoc x.back,x.returnTrip,D.left,y.returnTrip]

def through : Interpretation C E where
  obj X := G.obj (F.obj X)
  map m := G.map (F.map m)
  identity _ := by rw [F.identity,G.identity]
  composition _ _ := by rw [F.composition,G.composition]
  faithful _ _ e := F.faithful _ _ (G.faithful _ _ e)
  full := by
    intro X Y f
    obtain ⟨g,rfl⟩ := G.full f
    obtain ⟨h,rfl⟩ := F.full g
    exact ⟨h,rfl⟩
  represents := by
    intro A
    obtain ⟨Y,⟨k⟩⟩ := G.represents A
    obtain ⟨X,⟨l⟩⟩ := F.represents Y
    exact ⟨X,⟨linkIso (mapIso G l) k⟩⟩

end Catena.Universal.Comparison
