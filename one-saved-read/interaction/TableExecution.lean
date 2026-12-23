import TableNecessity

/-! One callable route from the finite schedule through the
    four instructions to the executable program, exactly the same
    one whose ARM64 paths and offline checker have been verified. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


open Audit.Geometry

universe w
variable {M : Display C K} {X Y : C.Obj}
variable {m n : Nat} {seed : Audit.Batch m} {c : Audit.Terms n} {t : Custody.Term n}

def lower (d : Machine M) (a : Audit.Batch n) (c : Audit.Terms n) (t : Custody.Term n)
    (i : Iso (C:=model) (M.form X).val (publicInput t.plan))
    (j : Iso (C:=model) (M.form Y).val (tickets (questions n))) : Option (List UInt8) :=
  (realize d i j (book a c t.plan)).map (Custody.generate t)

theorem selected (d : Machine M) (a : Audit.Batch n) (h : Custody.Admitted c t)
    (i : Iso (C:=model) (M.form X).val (publicInput t.plan))
    (j : Iso (C:=model) (M.form Y).val (tickets (questions n))) :
    lower d a c t i j = some (Custody.emit (Custody.normalize t)) := by
  rw [lower,realized,Option.map_some,Custody.generate,Custody.specializes a h]

def Executable (d : Machine M) (same : M.Detects) (names : M.Covers)
    (a : Audit.Batch n) (c : Audit.Terms n) (t : Custody.Term n)
    (h : Custody.Admitted c t) :=
  ∃ X Y, ∃ i : Iso (C:=model) (M.form X).val (publicInput t.plan),
    ∃ j : Iso (C:=model) (M.form Y).val (tickets (questions n)),
    ∃ bs, lower d a c t i j = some bs ∧
      Custody.Realization.{u,v,w} (presenter M same names (supplies d)) a c t h bs

theorem produce (d : Machine M) (same : M.Detects) (names : M.Covers)
    (sample : Saving M seed) (s : Match M sample)
    (a : Audit.Batch n) (b : Custody.Fits n) (z : Fin n) (h : Custody.Admitted c t) :
    Executable.{u,v,w} d same names a c t h := by
  let P := presenter M same names (supplies d)
  have k := pilot M names (supplies d) sample s
  have r := Custody.implements.{u,v,w} P k a b z h
  obtain ⟨X,Y,i,j,_⟩ := r.generated
  exact ⟨X,Y,i,j,_,selected d a h i j,r⟩

theorem result (d : Machine M) (same : M.Detects) (names : M.Covers)
    (sample : Saving M seed) :
    Match M sample ↔
      Custody.Consequences.{u,v,w} (presenter M same names (supplies d)) ∧
      ∀ {n : Nat} (a : Audit.Batch n) (_ : Custody.Fits n) (_ : Fin n)
        (c : Audit.Terms n) (t : Custody.Term n) (h : Custody.Admitted c t),
          Executable.{u,v,w} d same names a c t h := by
  have e := (threshold.{u,v,w} M same names (supplies d) sample).2.2.2
  refine ⟨fun s => ⟨e.mp s,?_⟩,fun k => e.mpr k.1⟩
  intro n a b z c t h
  exact produce d same names sample s a b z h

theorem solve (d : Machine M) (same : M.Detects) (names : M.Covers)
    (sample : Saving M seed) (s : Match M sample)
    (a : Audit.Batch n) (b : Custody.Fits n) (z : Fin n)
    (c : Audit.Terms n) (desk : Audit.Desk n) (ok : Audit.Meets a c desk)
    (guards : List Interaction.Storage.Offer) :
    ∃ t : Custody.Term n, ∃ h : Custody.Admitted c t, t.guards = guards ∧
      Audit.Refines t.plan desk ∧ Audit.AtMost c.price (Audit.compile t.plan) desk ∧
      Audit.Optimal a c (Audit.compile t.plan) ∧ Executable.{u,v,w} d same names a c t h := by
  obtain ⟨p,h,r,e⟩ := Audit.complete ok
  exact ⟨⟨p,guards⟩,h,rfl,r,e,Audit.optimal a h,
    produce d same names sample s a b z (t:=⟨p,guards⟩) h⟩

end Catena.Instructions
