import ScopeCompose

/-! Tensor two pure review spans, retaining both handles and the
    pairing of private inputs. No diagonal on execution credits. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

open Universal Universal.Views Audit.Geometry

variable {A B D E : Site} {n m : Nat}

theorem paired_mono (p : Move A B) (q : Move D E)
    (x : Monic (C:=model) p) (y : Monic (C:=model) q) :
    Monic (C:=model) (together p q) :=
  (monic_iff _).mpr ⟨fun _ _ e => Prod.ext (private_mono _ x (congrArg Prod.fst e))
    (private_mono _ y (congrArg Prod.snd e)),
    fun _ _ e => Prod.ext (public_mono _ x (congrArg Prod.fst e))
    (public_mono _ y (congrArg Prod.snd e))⟩

def pair (p : Calls.Part (C:=model) A B) (q : Calls.Part (C:=model) D E) :
    Calls.Part (C:=model) (Views.pair A D) (Views.pair B E) :=
  ⟨Views.pair p.dom q.dom,together p.input q.input,together p.output q.output,
    paired_mono _ _ p.mono q.mono⟩

theorem pair_eq {p p' : Move A B} {q q' : Move D E}
    (h : p = p') (k : q = q') : together p q = together p' q' := by
  rw [h,k]

theorem substitute {p p' : Calls.Part (C:=model) A B}
    {q q' : Calls.Part (C:=model) D E}
    (h : Calls.Isomorphic p p') (k : Calls.Isomorphic q q') :
    Calls.Isomorphic (pair p q) (pair p' q') := by
  obtain ⟨i,l,r⟩ := h
  obtain ⟨j,l',r'⟩ := k
  refine ⟨jointIso i j,?_,?_⟩
  · exact (together_comp _ _ _ _).trans (pair_eq l l')
  · exact (together_comp _ _ _ _).trans (pair_eq r r')

theorem separated (u : Signature n) (v : Signature m)
    (h : Audit.Form u.plan) (k : Audit.Form v.plan)
    (o p : Offer) :
    model.comp (pair (span u h) (span v k)).output (together (guard n o) (guard m p)) =
      (pair (span (u.restrict o) h) (span (v.restrict p) k)).output :=
  pair_eq (reduce_guard u h o) (reduce_guard v k p)

def readBack (c : Audit.Terms n) (u : Signature n) (h : Audit.Form u.plan)
    (w : Audit.Input n) (o : Offer) : Trace n :=
  let a := (meaning u h).owner w
  trace c w (Audit.handle u.plan w.1) (a.2.1.val,a.2.2.1)
    (pick (both o (decodeRight a.2.2.2)))

theorem recovered (c : Audit.Terms n) (u : Signature n) (h : Audit.Form u.plan)
    (w : Audit.Input n) (o : Offer) :
    readBack c u h w o = publicRun c u w o := by
  rcases w with ⟨p,b⟩
  cases b <;> rfl

theorem private_reply (u : Signature n) (h : Audit.Form u.plan)
    (w : Audit.Input n) (x : (response n).owner.val) :
    (Calls.run (span u h)).replies (T:=unit)
      (atOwner (X:=request n) (w,Audit.handle u.plan w.1)) (atOwner (X:=response n) x)
    ↔ (meaning u h).owner w = x := by
  constructor
  · rintro ⟨f,l,r⟩
    have e : f.owner () = w :=
      congrArg (fun a : Move unit (request n) => (a.owner ()).1) l
    exact (congrArg (meaning u h).owner e).symm.trans
      (congrArg (fun a : Move unit (response n) => a.owner ()) r)
  · rintro rfl
    exact ⟨atOwner (X:=Audit.Geometry.file u.plan) w,rfl,rfl⟩

theorem coupled (a : Audit.Batch n) (b : Audit.Batch m)
    {s : Term n} {t : Term m} {c : Audit.Terms n} {d : Audit.Terms m}
    (h : Admitted c s) (k : Admitted d t)
    (w : Audit.Input n) (v : Audit.Input m) (o p : Offer) :
    (readBack c (normalize s) (admitted_form h) w o,
     readBack d (normalize t) (admitted_form k) v p) =
    (source a c s w o,source b d t v p) := by
  erw [recovered,recovered,erased a h,erased b k]

end Catena.Custody
