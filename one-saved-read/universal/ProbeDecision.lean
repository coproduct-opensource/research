import AbsentCases

/-! A finite search decides whether the extra probe is
    available, given any truth table for the full interface. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

def Collision (H : Site) :=
  ∃ x y, x ≠ y ∧ H.report x = H.report y

theorem check_collision (H : Site) : Collision H ∨ Function.Injective H.report := by
  let check (x y : H.owner.val) := decide (x ≠ y) && decide (H.report x = H.report y)
  cases e : H.owner.values.any (fun x => H.owner.values.any (check x)) with
  | true =>
    obtain ⟨x,_,r⟩ := List.any_eq_true.mp e
    obtain ⟨y,_,s⟩ := List.any_eq_true.mp r
    exact Or.inl ⟨x,y,of_decide_eq_true (Bool.and_eq_true_iff.mp s).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp s).2⟩
  | false =>
    right
    intro x y s
    by_cases d : x = y
    · exact d
    have z : check x y = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true d,decide_eq_true s⟩
    exact False.elim (Bool.noConfusion (e.symm.trans
      (List.any_eq_true.mpr ⟨x,H.owner.member x,List.any_eq_true.mpr ⟨y,H.owner.member y,z⟩⟩)))

theorem probe_at_collision (h : AllMatches (frame K)) (u : K.has H)
    (c : Collision H) : Nonempty (Probe K) ∨ NoProbe K := by
  obtain ⟨x,y,d,q⟩ := c
  let f := atOwner (X:=H) x
  let g := atOwner (X:=H) y
  let I : Local K := ⟨unit,K.blank⟩
  obtain ⟨D,m,_,records⟩ := equalizer (C:=frame K) (X:=I) (Y:=⟨H,u⟩) h f g
  have sound : model.comp m f = model.comp m g :=
    (records (T:=D) m).mpr ⟨model.ident _,rfl⟩
  have absent (i : D.val.owner.val) : False :=
    d (congrArg (fun a : Move D.val H => a.owner i) sound)
  cases e : D.val.guest.values with
  | cons b _ => exact Or.inl ⟨D.val,D.property,absent,b⟩
  | nil =>
    right
    intro a
    obtain ⟨l,_⟩ := (records (T:=⟨a.G,a.admitted⟩) (model.forget _)).mp
      (Views.ext (fun i => False.elim (a.absent i)) (fun _ => q))
    exact List.not_mem_nil (e ▸ D.val.guest.member (l.guest a.report))

theorem decide_probe (h : Elementary (frame K)) : Nonempty (Probe K) ∨ NoProbe K := by
  obtain ⟨t⟩ := h.truth
  rcases check_collision t.obj.val with c|i
  · exact probe_at_collision h.matchesAll t.obj.property c
  · right
    intro a
    obtain ⟨x,y,d,e⟩ := pair_forced a h t
    exact d (i e)

theorem owners_determine (w : Whole A) {f g : Move A B}
    (h : ∀ i, f.owner i = g.owner i) : f = g := by
  refine Views.ext h ?_
  intro y
  obtain ⟨x,rfl⟩ := w y
  exact (f.preserves x).symm.trans ((congrArg B.report (h x)).trans (g.preserves x))

def two {L : Type} (a b : L) (i : Bool) := if i then a else b

def reveal (H : Site) (a b : H.owner.val) (e : H.report a = H.report b) :
    Move (visible bit) H :=
  ⟨fun i => two a b (i),fun _ => H.report a,by
    intro i; cases i; exact e.symm; rfl⟩

/-- If owner points determine every arrow, the map from a public
    choice to a hidden pair is monic. Its characteristic program
    would have to admit a private selector that distinguishes the
    pair in public, in conflict with the report law. -/
theorem transparent (v : K.has (visible bit)) (t : Truth (frame K))
    (p : NoProbe K) (h : K.has H) : Function.Injective H.report := by
  intro a b e
  let A : Local K := ⟨visible bit,v⟩
  let B : Local K := ⟨H,h⟩
  let m := reveal H a b e
  by_cases d : a = b
  · exact d
  have mono : Monic (C:=frame K) (A:=A) (B:=B) m := by
    intro X r s eq
    refine owners_determine (total v t p X.property) ?_
    intro u
    have k : (two a b (r.owner u)) = (two a b (s.owner u)) :=
      congrArg (fun z : Move X.val H => z.owner u) eq
    cases j : r.owner u <;> cases l : s.owner u <;> first | rfl | rw [j,l] at k
    · exact False.elim (d k.symm)
    · exact False.elim (d k)
  obtain ⟨f,w⟩ := t.name (observed (C:=frame K) (A:=A) (X:=B) m mono)
  have yes := (w (T:=A) m).mpr ⟨model.ident _,rfl⟩
  have atBit (i) : f.owner (m.owner i) = t.yes.owner () :=
    congrArg (fun r : Move (visible bit) t.obj.val => r.owner i) yes
  let k := tell (A:=H) H a b e (fun x => decide (x = a))
  have eq : model.comp k f = model.comp (model.forget H) t.yes := by
    apply owners_determine (total v t p h)
    exact fun i => atBit (decide (i = a))
  obtain ⟨s,z⟩ := (w (T:=B) k).mp eq
  have l := confinement s e
  have c : s.owner a = s.owner b := l
  have j (i) : m.owner (s.owner i) = if decide (i = a) then a else b :=
    congrArg (fun r : Move H H => r.owner i) z
  have diff := (j a).symm.trans ((congrArg m.owner c).trans (j b))
  simpa [Ne.symm d] using diff

end Catena.Universal.Views.Formats
