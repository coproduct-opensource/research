import TwoViewTheorem

/-! Finite witness tables for the weaker interfaces. These
    constructions work at every catalogue size. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

def agreeing (f g : Move A B) : Mask A where
  owner x := decide (f.owner x = g.owner x)
  guest y := decide (f.guest y = g.guest y)
  down x e := decide_eq_true ((f.preserves x).symm.trans
    ((congrArg B.report (of_decide_eq_true e)).trans (g.preserves x)))

theorem agreed (f g : Move A B) : Log f g (inclusion (agreeing f g)) where
  privateKey _ _ := Subtype.ext
  publicKey _ _ := Subtype.ext
  owners x := by
    constructor
    · rintro ⟨p,rfl⟩
      exact of_decide_eq_true p.property
    · intro e
      exact ⟨⟨x,decide_eq_true e⟩,rfl⟩
  guests y := by
    constructor
    · rintro ⟨p,rfl⟩
      exact of_decide_eq_true p.property
    · intro e
      exact ⟨⟨y,decide_eq_true e⟩,rfl⟩

theorem exercise (ok : ∀ {A B}, K.has A → K.has B → ∀ f g : Move A B,
    K.has (accepted (agreeing f g))) : Reconcile K :=
  fun a b f g => ⟨_,ok a b f g,_,agreed f g⟩

theorem join_injective (a : Function.Injective A.report) (b : Function.Injective B.report) :
    Function.Injective (pair A B).report := fun _ _ e =>
  Prod.ext (a (congrArg Prod.fst e)) (b (congrArg Prod.snd e))

theorem join_whole (a : Whole A) (b : Whole B) : Whole (pair A B) := by
  intro z
  obtain ⟨x,p⟩ := a z.1
  obtain ⟨y,q⟩ := b z.2
  exact ⟨(x,y),Prod.ext p q⟩

theorem stays_separate (a : Function.Injective A.report) (p : Mask A) :
    Function.Injective (accepted p).report :=
  fun _ _ e => Subtype.ext (a (congrArg Subtype.val e))

def publicOnly : Kit where
  has := Transparent
  blank := clear done
  join a b := ⟨join_injective a.separated b.separated,join_whole a.total b.total⟩

def separated : Kit where
  has A := Function.Injective A.report
  blank _ _ e := e
  join := join_injective

theorem public_work : Reconcile publicOnly := by
  apply exercise
  intro A B a b f g
  refine ⟨stays_separate a.separated _,?_⟩
  intro y
  obtain ⟨x,w⟩ := a.total y.val
  have e : f.guest (A.report x) = g.guest (A.report x) := w.symm ▸
    (show f.guest y.val = g.guest y.val from of_decide_eq_true y.property)
  have k := b.separated ((f.preserves x).trans (e.trans (g.preserves x).symm))
  exact ⟨⟨x,decide_eq_true k⟩,Subtype.ext w⟩

theorem without_gap :
    publicOnly.has (visible bit) ∧ Reconcile publicOnly ∧ ¬ Private publicOnly ∧
    ¬ publicOnly.has guestOnly ∧ Elementary (frame publicOnly) := by
  have a : Flat publicOnly := fun h => h
  refine ⟨clear bit,public_work,fun h => private_not_flat h a,?_,
    (two_view (K:=publicOnly) (clear bit)).mpr ⟨public_work,Or.inl a⟩⟩
  intro h
  obtain ⟨x,_⟩ := h.total ()
  exact Fin.elim0 x

theorem without_private :
    separated.has (visible bit) ∧ separated.has guestOnly ∧ Reconcile separated ∧
    ¬ Private separated ∧ ¬ Elementary (frame separated) := by
  have a : separated.has guestOnly := fun x => Fin.elim0 x
  have no : ¬Private separated := by
    rintro ⟨A,p,x,y,d,e⟩
    exact d (p e)
  exact ⟨(clear bit).separated,a,
    exercise (fun p _ f g => stays_separate p (agreeing f g)),no,
    fun e => no (private_forced (basic a) e)⟩

def noMixed : Kit where
  has A := (∀ _ : A.owner.val, False) ∨ Whole A
  blank := Or.inr (clear done).total
  join := by
    rintro A B (a|a) (b|b)
    · exact Or.inl (fun x => a x.1)
    · exact Or.inl (fun x => a x.1)
    · exact Or.inl (fun x => b x.2)
    · exact Or.inr (join_whole a b)

theorem without_matching :
    noMixed.has (visible bit) ∧ noMixed.has guestOnly ∧ Private noMixed ∧
    ¬ Reconcile noMixed ∧ ¬ Elementary (frame noMixed) := by
  have a : noMixed.has guestOnly := Or.inl Fin.elim0
  have v : noMixed.has (visible bit) := Or.inr (clear bit).total
  have q : noMixed.has secret := Or.inr fun _ => ⟨true,rfl⟩
  have no : ¬Reconcile noMixed := by
    intro r
    let f : Move (visible bit) secret := ⟨id,fun _ => (),fun _ => rfl⟩
    let g : Move (visible bit) secret := ⟨fun _ => true,fun _ => (),fun _ => rfl⟩
    obtain ⟨D,d,m,l⟩ := r v q f g
    obtain ⟨x,_⟩ := (l.owners true).mpr rfl
    obtain ⟨y,z⟩ := (l.guests false).mpr rfl
    rcases d with e|t
    · exact e x
    · obtain ⟨u,rfl⟩ := t y
      have k : m.owner u = true := (l.owners _).mp ⟨u,rfl⟩
      exact Bool.noConfusion (k.symm.trans ((m.preserves u).trans z))
  exact ⟨v,a,⟨secret,q,false,true,Bool.noConfusion,rfl⟩,no,
    fun h => no (records_forced (basic a) h.matchesAll)⟩

end Catena.Universal.Views.Formats
