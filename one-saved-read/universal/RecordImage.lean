import RecordTasks

/-! Matching records have an exact observable meaning. All
    inversions use finite search in the supplied catalogue. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

variable {f g : Move A B} {m : Move D A} {n : Move X A}

theorem Log.mono (r : Log f g m) : Monic (C:=model) m :=
  (monic_iff _).mpr ⟨r.privateKey,r.publicKey⟩

theorem Log.table (r : Log f g m) (s : Log f g n) :
    ∃ p : Move X D, model.comp p m = n := by
  apply (covered m r.mono n).mp
  exact ⟨fun x => (member_iff (A:=D.owner) (X:=A.owner) m.owner _).mpr
    ((r.owners _).mpr ((s.owners _).mp ⟨x,rfl⟩)),
    fun y => (member_iff (A:=D.guest) (X:=A.guest) m.guest _).mpr
    ((r.guests _).mpr ((s.guests _).mp ⟨y,rfl⟩))⟩

theorem Log.equivalent (r : Log f g m) (s : Log f g n) :
    Nonempty (Iso (C:=model) D X) := by
  obtain ⟨p,h⟩ := s.table r
  obtain ⟨q,k⟩ := r.table s
  refine ⟨p,q,r.mono _ _ ?_,s.mono _ _ ?_⟩
  · exact (congrArg (fun v : Move X A => model.comp p v) k).trans h
  · exact (congrArg (fun v : Move D A => model.comp q v) h).trans k

def tell (H : Site) (a b : H.owner.val) (e : H.report a = H.report b)
    (p : A.owner.val → Bool) : Move A H where
  owner x := if p x then a else b
  guest _ := H.report a
  preserves _ := by split <;> first | rfl | exact e.symm

def showPublic (p : A.guest.val → Bool) : Move A (visible bit) where
  owner x := p (A.report x)
  guest x := p x
  preserves _ := rfl

def testRows (H : Site) (a b : H.owner.val) (e : H.report a = H.report b)
    (p : Mask A) : Move A (pair H (visible bit)) :=
  model.pack (tell H a b e p.owner) (showPublic p.guest)

def accept (H : Site) (a : H.owner.val) (A : Site) :
    Move A (pair H (visible bit)) :=
  ⟨fun _ => (a,true),fun _ => (H.report a,true),fun _ => rfl⟩

theorem table_test {a b : H.owner.val} (d : a ≠ b) (e : H.report a = H.report b)
    (j : Monic (C:=model) n) :
    Log (testRows H a b e (compile n)) (accept H a A) n := by
  refine ⟨private_mono _ j,public_mono _ j,?_,?_⟩
  · intro x
    rw [← member_iff (A:=X.owner) (X:=A.owner)]
    change (compile n).owner x = true ↔
      ((if (compile n).owner x then a else b), (compile n).guest (A.report x)) = (a,true)
    constructor
    · intro y
      rw [ite_eq_left y,(compile n).down _ y]
    · intro h
      have k := congrArg Prod.fst h
      cases u : (compile n).owner x
      · rw [u] at k
        exact False.elim (d k.symm)
      · rfl
  · intro y
    rw [← member_iff (A:=X.guest) (X:=A.guest)]
    exact ⟨fun h => Prod.ext rfl h,fun h => congrArg Prod.snd h⟩

theorem store_image (r : Reconcile K) (t : K.has (visible bit)) (h : Private K)
    (adm : K.has A) (j : Monic (C:=model) n) : Stores K X := by
  obtain ⟨H,p,a,b,d,e⟩ := h
  obtain ⟨D,v,m,log⟩ := r adm (K.join p t) (testRows H a b e (compile n)) (accept H a A)
  exact ⟨D,v,log.equivalent (table_test d e j)⟩

end Catena.Universal.Views.Formats
