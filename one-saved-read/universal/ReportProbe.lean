import RecordTasks

/-! Two probes suffice to recover all matching records. One probe
    sees only the guest field, even at an unreachable report. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

structure Probe (K : Kit) where
  G : Site
  admitted : K.has G
  absent : ∀ _ : G.owner.val, False
  report : G.guest.val

def basic (a : K.has guestOnly) : Probe K :=
  ⟨guestOnly,a,Fin.elim0,()⟩

def peek (a : Probe K) (y : X.guest.val) : Move a.G X :=
  ⟨fun x => False.elim (a.absent x),fun _ => y,fun x => False.elim (a.absent x)⟩

theorem local_log (a : Probe K)
    {A B : Local K} (f g : Move A.val B.val)
    (h : AllMatches (frame K)) :
    ∃ D, K.has D ∧ ∃ m : Move D A.val, Log f g m := by
  obtain ⟨D,m,inj,records⟩ := equalizer (C:=frame K) (X:=A) (Y:=B) h f g
  change Local K at D
  change Move D.val A.val at m
  have sound : model.comp m f = model.comp m g :=
    (records (T:=D) m).mpr ⟨model.ident _,rfl⟩
  have oi : Function.Injective m.owner := by
    intro x y e
    have s := inj (X:=⟨unit,K.blank⟩) (atOwner x) (atOwner y)
      (Views.ext (fun _ => e) (fun _ => (m.preserves x).symm.trans
        ((congrArg A.val.report e).trans (m.preserves y))))
    exact congrArg (fun p : Move unit D.val => p.owner ()) s
  have gi : Function.Injective m.guest := by
    intro x y e
    have s := inj (X:=⟨a.G,a.admitted⟩) (peek a x) (peek a y)
      (Views.ext (fun i => False.elim (a.absent i)) (fun _ => e))
    exact congrArg (fun p : Move a.G D.val => p.guest a.report) s
  refine ⟨D.val,D.property,m,oi,gi,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨d,rfl⟩
      exact congrArg (fun p : Move D.val B.val => p.owner d) sound
    · intro e
      obtain ⟨d,j⟩ := (records (T:=⟨unit,K.blank⟩) (atOwner x)).mp
        (Views.ext (fun _ => e) (fun _ => (f.preserves x).symm.trans
          ((congrArg B.val.report e).trans (g.preserves x))))
      exact ⟨d.owner (),congrArg (fun p : Move unit A.val => p.owner ()) j⟩
  · intro x
    constructor
    · rintro ⟨d,rfl⟩
      exact congrArg (fun p : Move D.val B.val => p.guest d) sound
    · intro e
      obtain ⟨d,j⟩ := (records (T:=⟨a.G,a.admitted⟩) (peek a x)).mp
        (Views.ext (fun i => False.elim (a.absent i)) (fun _ => e))
      exact ⟨d.guest a.report,congrArg (fun p : Move a.G A.val => p.guest a.report) j⟩

theorem records_forced (a : Probe K) (h : AllMatches (frame K)) :
    Reconcile K :=
  fun p q f g => local_log (A:=⟨_,p⟩) (B:=⟨_,q⟩) a f g h

/-- The public record exists yet the corresponding private input
    cannot be supplied. The code naming this test agrees publicly
    with acceptance and differs privately. -/
theorem secret_forced (a : Probe K) (s : ∀ u v : a.G.guest.val, u = v) (t : Truth (frame K)) :
    ∃ x y, x ≠ y ∧ t.obj.val.report x = t.obj.val.report y := by
  let U : Local K := ⟨unit,K.blank⟩
  let G : Local K := ⟨a.G,a.admitted⟩
  let m := (frame K).forget G
  have mono : Monic (C:=frame K) (A:=G) (B:=U) m :=
    fun p _ _ => Views.ext (fun i => False.elim (a.absent (p.owner i))) (fun _ => s _ _)
  obtain ⟨f,w⟩ := t.name (observed (C:=frame K) (A:=G) (X:=U) m mono)
  change Move unit t.obj.val at f
  have e : model.comp (model.forget a.G) f =
      model.comp (model.forget a.G) t.yes :=
    (w (T:=G) m).mpr ⟨model.ident _,rfl⟩
  have eg : f.guest () = t.yes.guest () :=
    congrArg (fun v : Move a.G t.obj.val => v.guest a.report) e
  refine ⟨f.owner (),t.yes.owner (),?_,
    (f.preserves ()).trans (eg.trans (t.yes.preserves ()).symm)⟩
  intro same
  have b : f = t.yes := Views.ext (fun _ => same) (fun _ => eg)
  obtain ⟨r,_⟩ := (w (T:=U) (model.ident unit)).mp b
  exact a.absent (r.owner ())

theorem pair_forced (a : Probe K) (h : Elementary (frame K)) (t : Truth (frame K)) :
    ∃ x y, x ≠ y ∧ t.obj.val.report x = t.obj.val.report y := by
  obtain ⟨D,d,m,r⟩ := records_forced a h.matchesAll a.admitted a.admitted
    (model.ident _) (peek a a.report)
  obtain ⟨y,_⟩ := (r.guests a.report).mpr rfl
  let q : Probe K := ⟨D,d,fun x => a.absent (m.owner x),y⟩
  have s (u v : q.G.guest.val) : u = v :=
    r.publicKey (((r.guests _).mp ⟨u,rfl⟩).trans ((r.guests _).mp ⟨v,rfl⟩).symm)
  exact secret_forced q s t

theorem private_forced (a : Probe K) (h : Elementary (frame K)) :
    Private K := by
  obtain ⟨t⟩ := h.truth
  exact ⟨t.obj.val,t.obj.property,pair_forced a h t⟩

end Catena.Universal.Views.Formats
