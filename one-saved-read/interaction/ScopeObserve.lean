import ScopeTerm

/-! A context includes an authenticated paid input and a further
    restriction at use. The observer sees the review log and route,
    including failure and the two logical charges. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {s t : Term n} {c : Audit.Terms n}

structure Trace (n : Nat) where
  handle : Fin n
  probes : List (Fin n × Bool)
  answer : Bool
  bill : Audit.Bill
  route : Route
  deriving DecidableEq

def trace (c : Audit.Terms n) (w : Audit.Input n) (h : Fin n)
    (out : Audit.Tape n × Bool) (r : Route) : Trace n :=
  ⟨h,out.1.map (fun j => (j,Audit.bit w j)),out.2,Audit.pay c.price out.1,
    if out.2 then r else .refuse⟩

def source (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (w : Audit.Input n) (o : Offer) :=
  let z := Audit.handle t.plan w.1
  let tree := Audit.Geometry.machine a c t.plan z
  trace c w z (Audit.walk (Audit.cell a w) tree) (decideEach t.guards o)

def publicRun (c : Audit.Terms n) (s : Signature n) (w : Audit.Input n) (o : Offer) :=
  trace c w (Audit.handle s.plan w.1) (Audit.tape s.plan w,w.2) (pick (both o s.rights))

def Admitted (c : Audit.Terms n) (t : Term n) := t.plan ∈ Audit.candidates c

def Equal (a : Audit.Batch n) (c : Audit.Terms n) (s t : Term n) :=
  ∀ w o, source a c s w o = source a c t w o

theorem erased (a : Audit.Batch n) (h : Admitted c t) (w : Audit.Input n) (o : Offer) :
    source a c t w o = publicRun c (normalize t) w o := by
  unfold source
  simp only [(Audit.Geometry.execute a h w).1,fuse]
  rfl

theorem success_log (a : Audit.Batch n) (h : Admitted c t) (i : Fin n) (o : Offer) :
    let z := source a c t (i,true) o
    z.probes.map Prod.fst = t.plan i ∧ z.route = pick (both o (normalize t).rights) := by
  rw [erased a h]
  refine ⟨?_,rfl⟩
  simp [publicRun,normalize,trace,Audit.tape,Audit.yes,Function.comp_def]

theorem injective_signature {x y : Signature n}
    (p : x.plan = y.plan) (q : x.rights = y.rights) : x = y := by
  cases x; cases y; congr

theorem observations (a : Audit.Batch n) (i : Fin n)
    (h : Admitted c s) (k : Admitted c t) :
    Equal a c s t ↔ normalize s = normalize t := by
  constructor
  · intro e
    apply injective_signature
    · exact funext fun j => (success_log a h j all).1.symm.trans
        ((congrArg (fun x : Trace n => x.probes.map Prod.fst) (e (j,true) all)).trans
          (success_log a k j all).1)
    · exact (restrictions_detect _ _).mp fun o => (success_log a h i o).2.symm.trans
        ((congrArg Trace.route (e (i,true) o)).trans (success_log a k i o).2)
  · intro m w o
    rw [erased a h,erased a k,m]

theorem congruence (a : Audit.Batch n) (i : Fin n)
    (h : Admitted c s) (k : Admitted c t) (e : Equal a c s t)
    (g : List Offer) (o : Offer) :
    Equal a c ((s.thenDo g).limit o) ((t.thenDo g).limit o) := by
  have m := (observations a i h k).mp e
  apply (observations a i (s:=(s.thenDo g).limit o) (t:=(t.thenDo g).limit o) h k).mpr
  rw [restrict,restrict,compose,compose,m]

def simple (s : Signature n) : Term n := ⟨s.plan,[s.rights]⟩

theorem section_plan (v : Signature n) : normalize (simple v) = v := by
  exact injective_signature rfl (unit_r v.rights)

theorem normal_form (a : Audit.Batch n) (i : Fin n) (h : Admitted c t) :
    Equal a c t (simple (normalize t)) ∧
    ∀ s, Admitted c (simple s) → Equal a c t (simple s) → s = normalize t := by
  refine ⟨(observations a i h (t:=simple (normalize t)) h).mpr (section_plan _).symm,?_⟩
  intro v k q
  exact (section_plan v).symm.trans ((observations a i h k).mp q).symm

end Catena.Custody
