import MenuClassification
import RecordLimits

/-! The visible bit need not be a named format. An embedding of the
    bit at both views suffices. Fragments below are an auxiliary
    collection of codes. They are never assumed to be stored. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {K : Kit} {A B D X Y : Site}

theorem mono_after {f : Move X A} {g : Move A B}
    (p : Monic (C:=model) f) (q : Monic (C:=model) g) :
    Monic (C:=model) (model.comp f g) :=
  fun x y e => p x y (q _ _ e)

theorem product_code (a : Recordable K A) (b : Recordable K B) :
    Recordable K (Views.pair A B) := by
  obtain ⟨L,l,f,i⟩ := a
  obtain ⟨R,r,g,j⟩ := b
  let p := model.pack (model.comp (model.first A B) f) (model.comp (model.second A B) g)
  refine ⟨_,K.join l r,p,(monic_iff p).mpr ⟨?_,?_⟩⟩
  · exact fun x y e => Prod.ext (private_mono f i (congrArg Prod.fst e))
      (private_mono g j (congrArg Prod.snd e))
  · exact fun x y e => Prod.ext (public_mono f i (congrArg Prod.fst e))
      (public_mono g j (congrArg Prod.snd e))

theorem trivial_code (h : K.has A) : Recordable K A :=
  ⟨A,h,model.ident _,fun _ _ e => e⟩

def fragments (K : Kit) : Kit where
  has := Recordable K
  blank := trivial_code K.blank
  join := product_code

theorem private_fragment (h : Formats.Private K) : Formats.Private (fragments K) := by
  obtain ⟨H,l,a,b,d,e⟩ := h
  exact ⟨H,trivial_code l,a,b,d,e⟩

theorem name_all (h : Formats.Private K) (v : Recordable K (visible Finite.bit))
    (X : Site) : Recordable K X := by
  obtain ⟨A,⟨B,p,g,j⟩,f,i⟩ := encode (private_fragment h) v X
  exact ⟨_,p,model.comp f g,mono_after i j⟩

theorem postcompose {f g : Move A B} {m : Move X A} (r : Log f g m)
    {p : Move B D} (i : Monic (C:=model) p) :
    Log (model.comp f p) (model.comp g p) m where
  privateKey := r.privateKey
  publicKey := r.publicKey
  owners x := (r.owners x).trans ⟨congrArg p.owner,fun e => private_mono p i e⟩
  guests y := (r.guests y).trans ⟨congrArg p.guest,fun e => public_mono p i e⟩

theorem expose (h : Formats.Private K) (v : Recordable K (visible Finite.bit))
    (r : Reconcile K) : Formats.Complete K := by
  intro X
  obtain ⟨A,p,n,i⟩ := name_all h v X
  obtain ⟨H,l,a,b,d,e⟩ := h
  obtain ⟨B,q,k,j⟩ := name_all (K:=K) ⟨H,l,a,b,d,e⟩ v
    (Views.pair H (visible Finite.bit))
  let f := testRows H a b e (Views.compile n)
  let g := accept H a A
  obtain ⟨D,z,m,t⟩ := r p q (model.comp f k) (model.comp g k)
  exact ⟨D,z,t.equivalent (postcompose (table_test d e i) j)⟩

theorem recovered (h : Formats.Complete K) : Reconcile K := by
  obtain ⟨G,g,⟨i⟩⟩ := h guestOnly
  let a : Probe K := ⟨G,g,fun x => Fin.elim0 (i.to.owner x),i.back.guest ()⟩
  intro A B p q f k
  exact records_forced a (rich K h).matchesAll p q f k

end Catena.Audit.Geometry
