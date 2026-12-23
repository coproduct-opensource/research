import FiniteFormats

/-! A complete case split can be made on one finite truth
    table. It does not require a decision procedure on all formats. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

def NoProbe (K : Kit) := Probe K → False

def Whole (A : Site) := ∀ y, ∃ x, A.report x = y

theorem private_input (p : NoProbe K) (h : K.has X) (y : X.guest.val) :
    Nonempty X.owner.val := by
  cases g : X.owner.values with
  | nil =>
    exact False.elim (p ⟨X,h,fun x => List.not_mem_nil (g ▸ X.owner.member x),y⟩)
  | cons a _ => exact ⟨a⟩

theorem alternative (v : K.has (visible bit)) (t : Truth (frame K)) :
    ∃ u, u ≠ t.yes.owner () := by
  let I : Local K := ⟨unit,K.blank⟩
  let B : Local K := ⟨visible bit,v⟩
  let m := atOwner (X:=visible bit) false
  have mono : Monic (C:=frame K) (A:=I) (B:=B) m :=
    fun _ _ _ => Views.ext (fun _ => rfl) (fun _ => rfl)
  obtain ⟨f,w⟩ := t.name (observed (C:=frame K) (A:=I) (X:=B) m mono)
  refine ⟨f.owner true,fun e => ?_⟩
  let z := atOwner (X:=visible bit) true
  have q : model.comp z f = t.yes :=
    Views.ext (fun _ => e) (fun _ => (f.preserves true).symm.trans
      ((congrArg t.obj.val.report e).trans (t.yes.preserves ())))
  obtain ⟨s,j⟩ := (w (T:=I) z).mp q
  exact Bool.noConfusion (congrArg (fun r : Move unit (visible bit) => r.owner ()) j)

def atHole (x : H.owner.val) (y : A.guest.val) (hole : ∀ i, A.report i ≠ y)
    (w : H.guest.val) : Move A H where
  owner _ := x
  guest z := if z = y then w else H.report x
  preserves i := by rw [ite_eq_right (hole i)]

/-- On a missing report, a privately false program can be sent to
    any truth value at that report. In the absence of pure guest
    probes all such programs would classify the same test. -/
theorem collapse (v : K.has (visible bit)) (t : Truth (frame K))
    (p : NoProbe K) (h : K.has A) {y : A.guest.val} (hole : ∀ i, A.report i ≠ y) :
    ∀ u w : t.obj.val.guest.val, u = w := by
  obtain ⟨b,d⟩ := alternative v t
  let i := (⟨A,h⟩ : Local K)
  let c := atHole (H:=t.obj.val) b y hole
  have all (T : Local K) (x : Move T.val A) (u w : t.obj.val.guest.val)
      (e : model.comp x (c u) = model.comp (model.forget T.val) t.yes) :
      model.comp x (c w) = model.comp (model.forget T.val) t.yes := by
    have none (a : T.val.owner.val) : False :=
      d (congrArg (fun r : Move T.val t.obj.val => r.owner a) e)
    exact Views.ext (fun a => False.elim (none a))
      (fun z => False.elim (p ⟨T.val,T.property,none,z⟩))
  intro u w
  have e : c u = c w := t.ext (X:=i) (c u) (c w) fun {T} x =>
    ⟨all T x u w,all T x w u⟩
  have k := congrArg (fun r : Move A t.obj.val => r.guest y) e
  change (if y = y then u else _) = (if y = y then w else _) at k
  simpa using k

/-- A constant owner table can still change a missing report.
    The classifier of a point has to detect this change. -/
theorem total (v : K.has (visible bit)) (t : Truth (frame K))
    (p : NoProbe K) (h : K.has A) : Whole A := by
  intro y
  rw [← member_iff (A:=A.owner) (X:=A.guest)]
  suffices member (A:=A.owner) (X:=A.guest) A.report y ≠ false by simpa using this
  intro e
  have gap (x) (r : A.report x = y) : False :=
    Bool.noConfusion (e.symm.trans ((member_iff (A:=A.owner) (X:=A.guest) _ _).mpr ⟨x,r⟩))
  have one := collapse v t p h gap
  obtain ⟨b⟩ := private_input p h y
  let I : Local K := ⟨unit,K.blank⟩
  let X : Local K := ⟨A,h⟩
  let m := atOwner (X:=A) b
  have mono : Monic (C:=frame K) (A:=I) (B:=X) m :=
    fun _ _ _ => Views.ext (fun _ => rfl) (fun _ => rfl)
  obtain ⟨f,w⟩ := t.name (observed (C:=frame K) (A:=I) (X:=X) m mono)
  have z := (w (T:=I) m).mpr ⟨model.ident _,rfl⟩
  have yes : f.owner b = t.yes.owner () :=
    congrArg (fun r : Move unit t.obj.val => r.owner ()) z
  let g := atHole (H:=A) b y gap y
  obtain ⟨s,j⟩ := (w (T:=X) g).mp (Views.ext (fun _ => yes) (fun _ => one _ _))
  have k : A.report b = (if y = y then y else A.report b) :=
    congrArg (fun r : Move A A => r.guest y) j
  exact gap b (by simpa using k)

end Catena.Universal.Views.Formats
