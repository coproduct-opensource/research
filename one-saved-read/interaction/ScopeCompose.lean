import ScopeSpan

/-! Follow a paid review by a pure guard. Pullback retains the
    intermediate evidence. Restriction does not grant another read. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

open Universal Universal.Views

variable {n : Nat} {c : Audit.Terms n} {t : Term n}

def guard (n : Nat) (o : Offer) : Move (response n) (response n) where
  owner x := (x.1,x.2.1,x.2.2.1,encodeRight (both o (decodeRight x.2.2.2)))
  guest := id
  preserves _ := rfl

def enforce (n : Nat) (o : Offer) :
    Calls.Part (C:=model) (response n) (response n) :=
  ⟨_,model.ident _,guard n o,ident_monic _⟩

def pull (p : InteractionSpan n) (o : Offer) :
    Glue (C:=model) p.output (enforce n o).input where
  meet := p.dom
  l := model.ident _
  r := p.output
  agrees := rfl
  cover a _ eq := ⟨a,rfl,eq⟩
  unique _ _ l _ := l

theorem gate_rights (o : Offer) (b : Bool) (v : Offer) :
    both o (admitIf b v) = admitIf b (both o v) := by
  cases b <;> simp [admitIf,both,none]

theorem reduce_guard (u : Signature n) (h : Audit.Form u.plan) (o : Offer) :
    model.comp (meaning u h) (guard n o) = meaning (u.restrict o) h := by
  refine Views.ext ?_ (fun _ => rfl)
  intro w
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (congrArg encodeRight (gate_rights o w.2 u.rights))))

theorem factor (u : Signature n) (h : Audit.Form u.plan) (o : Offer) :
    Calls.compose (span u h) (enforce n o) (pull _ _) = span (u.restrict o) h :=
  congrArg (fun f => (⟨_,bindRow u.plan,f,bound_injective _⟩ : InteractionSpan n))
    (reduce_guard u h o)

theorem follows (h : Admitted c t) (o : Offer)
    (g : Glue (C:=model) (normal h).output (enforce n o).input) :
    Calls.Isomorphic (Calls.compose (normal h) (enforce n o) g)
      (normal (t:=t.limit o) (c:=c) h) := by
  erw [Calls.isomorphic_iff,Calls.execute_compose,← Calls.execute_compose _ _ (pull _ _)]
  exact congrArg Calls.run (factor _ _ _)

theorem guards (h : Admitted c t) (ls : List Offer) :
    Calls.compose (normal h) (enforce n (keep ls)) (pull _ _) =
      normal (t:=t.thenDo ls) (c:=c) h := by
  have e := compose t ls
  unfold normal
  erw [factor]
  exact (congrArg (fun r => span ⟨t.plan,r⟩ (admitted_form h))
    (congrArg Signature.rights e)).symm

theorem commute (n : Nat) (u v : Offer) :
    model.comp (guard n u) (guard n v) = guard n (both u v) := by
  refine Views.ext ?_ (fun _ => rfl)
  intro x
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (congrArg encodeRight ((regroup v u (decodeRight x.2.2.2)).symm.trans
      (congrArg (fun a => both a _) (exchange v u))))))

theorem binding (u : Signature n) (h : Audit.Form u.plan) (w : Audit.Input n)
    (z : Fin n) :
    (∃ y : Move unit (response n), (Calls.run (span u h)).replies (T:=unit)
      (atOwner (X:=request n) (w,z)) y) ↔ Audit.handle u.plan w.1 = z := by
  constructor
  · rintro ⟨_,f,l,_⟩
    have e : ((f.owner ()),Audit.handle u.plan (f.owner ()).1) = (w,z) :=
      congrArg (fun a : Move unit (request n) => a.owner ()) l
    have id : f.owner () = w := congrArg Prod.fst e
    exact (congrArg (fun x : Audit.Input n => Audit.handle u.plan x.1) id).symm.trans
      (congrArg Prod.snd e)
  · rintro rfl
    let f := atOwner (X:=Audit.Geometry.file u.plan) w
    exact ⟨_,f,rfl,rfl⟩

end Catena.Custody
