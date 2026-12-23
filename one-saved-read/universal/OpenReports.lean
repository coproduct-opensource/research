import ProbeDecision

/-! If every allowed report map is bijective, the owner
    table already gives every observable answer. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

structure Transparent (A : Site) : Prop where
  separated : Function.Injective A.report
  total : Whole A

def Flat (K : Kit) := ∀ {A}, K.has A → Transparent A

def Transparent.lift (h : Transparent A) (y : A.guest.val) :=
  (recover (A:=A.owner) (X:=A.guest) A.report y
    ((member_iff (A:=A.owner) (X:=A.guest) _ _).mpr (h.total y))).val

theorem Transparent.reports (h : Transparent A) (y : A.guest.val) :
    A.report (h.lift y) = y :=
  (recover (A:=A.owner) (X:=A.guest) A.report y
    ((member_iff (A:=A.owner) (X:=A.guest) _ _).mpr (h.total y))).property

theorem Transparent.restores (h : Transparent A) (x : A.owner.val) :
    h.lift (A.report x) = x := h.separated (h.reports _)

def Transparent.table (h : Transparent A) (p : A.owner.val → B.owner.val) : Move A B :=
  ⟨p,fun y => B.report (p (h.lift y)),fun x =>
    congrArg (fun z => B.report (p z)) (h.restores x).symm⟩

theorem clear (X : Catalogue) : Transparent (visible X) :=
  ⟨fun _ _ e => e,fun y => ⟨y,rfl⟩⟩

theorem flat_log (u : Transparent A) (w : Transparent B) (d : Whole D)
    {f g : Move A B} {m : Move D A}
    (key : Function.Injective m.owner)
    (row : ∀ x, (∃ i, m.owner i = x) ↔ f.owner x = g.owner x) :
    Log f g m := by
  refine ⟨key,?_,row,?_⟩
  · intro a b e
    obtain ⟨x,rfl⟩ := d a
    obtain ⟨y,rfl⟩ := d b
    exact congrArg D.report (key (u.separated
      ((m.preserves x).trans (e.trans (m.preserves y).symm))))
  · intro y
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨i,rfl⟩ := d b
      rw [← m.preserves,← f.preserves,← g.preserves,(row _).mp ⟨i,rfl⟩]
    · obtain ⟨x,rfl⟩ := u.total y
      intro e
      obtain ⟨z,rfl⟩ := (row x).mpr (w.separated
        ((f.preserves _).trans (e.trans (g.preserves _).symm)))
      exact ⟨D.report z,(m.preserves z).symm⟩

theorem flat_forced (u : Flat K) (h : AllMatches (frame K)) : Reconcile K := by
  intro A B a b f g
  obtain ⟨D,m,inj,records⟩ := equalizer (C:=frame K) (X:=⟨A,a⟩) (Y:=⟨B,b⟩) h f g
  have sound : model.comp m f = model.comp m g :=
    (records (T:=D) m).mpr ⟨model.ident _,rfl⟩
  refine ⟨D.val,D.property,m,flat_log (u a) (u b) (u D.property).total ?_ ?_⟩
  · intro x y e
    have s := inj (X:=⟨unit,K.blank⟩) (atOwner x) (atOwner y)
      (owners_determine (clear done).total (fun _ => e))
    exact congrArg (fun p : Move unit D.val => p.owner ()) s
  · intro x
    constructor
    · rintro ⟨d,rfl⟩
      exact congrArg (fun p : Move D.val B => p.owner d) sound
    · intro e
      obtain ⟨d,j⟩ := (records (T:=⟨unit,K.blank⟩) (atOwner x)).mp
        (owners_determine (clear done).total (fun _ => e))
      exact ⟨d.owner (),congrArg (fun p : Move unit A => p.owner ()) j⟩

theorem flat_complete (v : K.has (visible bit)) (u : Flat K) (r : Reconcile K)
    (C : Catalogue) : Stores K (visible C) := by
  obtain ⟨A,w,m,i⟩ := separate_guest (X:=visible C) v C.values
  have key : Function.Injective m.owner := by
    intro x y e
    exact i x (C.member x) y ((m.preserves x).symm.trans
      ((congrArg A.report e).trans (m.preserves y)))
  let f := (u w).table (B:=visible bit) (member (A:=C) (X:=A.owner) m.owner)
  let g := (u w).table (B:=visible bit) fun _ => true
  obtain ⟨D,d,n,s⟩ := r w v f g
  have t : Log f g m := flat_log (u w) (clear bit) (clear C).total key
    (fun x => (member_iff (A:=C) (X:=A.owner) m.owner x).symm)
  exact ⟨D,d,s.equivalent t⟩

def asFinite (v : K.has (visible bit)) (u : Flat K) (r : Reconcile K) :
    Comparison.Interpretation (frame K) finite where
  obj A := A.val.owner
  map f := f.owner
  identity _ := rfl
  composition _ _ := rfl
  faithful := by
    intro X _ f g e
    exact owners_determine (u X.property).total (congrFun e)
  full := by
    intro X _ k
    exact ⟨(u X.property).table k,rfl⟩
  represents := by
    intro C
    obtain ⟨X,x,⟨i⟩⟩ := flat_complete v u r C
    exact ⟨⟨X,x⟩,⟨i.to.owner,i.back.owner,
      congrArg (fun r : Move X X => r.owner) i.retrace,
      congrArg (fun r : Move (visible C) (visible C) => r.owner) i.returnTrip⟩⟩

end Catena.Universal.Views.Formats
